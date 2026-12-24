"""Regenerate the two vector figures, numerical results and the full-register experiment.
Python 3.10+, numpy, scipy, matplotlib. No network. Times below are tau=sqrt(n)*t.
"""
import numpy as np
import scipy.linalg as la
from scipy.optimize import brentq
from math import pi,sqrt,asin
from pathlib import Path
import matplotlib as mpl
mpl.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.patches import Circle
from matplotlib.lines import Line2D
mpl.rcParams.update({'font.family':'DejaVu Sans','font.size':9,'pdf.fonttype':42,
                     'axes.spines.top':False,'axes.spines.right':False,
                     'axes.linewidth':0.65,'xtick.major.width':.6,'ytick.major.width':.6})
gold='#ab5522'
blue='#195775'
ink='#182025'
gray='#646666'
def cut(n,L,kind='shared',m=0,shift=0.):
    # First two coordinates are the uniform and transverse modes for shared,
    # or uniform unmarked and marked modes for independent attachments at w.
    H=np.zeros((2+L,2+L))
    if kind=='shared':
        H[:2,:2]=[[1,sqrt(n-1)],[sqrt(n-1),-1]]
        H[0,2]=H[2,0]=sqrt(3*n)
        H[2,2]=-1
        v=np.eye(L+2)[0]
    else:
        H[:2,:2]=[[-1,sqrt(n-1)],[sqrt(n-1),1+shift]]
        H[1,2]=H[2,1]=sqrt(m)
        H[2,2]=-(n-1)
        v=np.r_[sqrt(1-1/n),1/sqrt(n),np.zeros(L)]
    for j in range(3,L+2):
        H[j,j]=-(n-1)
        H[j-1,j]=H[j,j-1]=1.
    e,A=la.eigh(H/sqrt(n))
    def evolve(tau,psi=v):
        return A@(np.exp(-1j*tau*e)*(A.T@psi))
    return evolve,v
def balance(n,L):
    E,v=cut(n,L)
    def p(t):return abs(E(t)[2])**2
    tau=brentq(lambda t:p(t)-.5,0,pi/4,xtol=1e-14)
    def echo(x):
        y=E(tau,x)
        y[2]*=-1
        return E(-tau,y)
    b=echo(v)
    b[0]=0
    return tau,p(pi/4),la.norm(echo(b)-v)
def full(n,r,L,w,tau):
    # Original graph. Each of the 3 entrances couples to both all-aligned
    # direction words at each site. All 2^r words are retained.
    d=2**r
    H=np.zeros((n*d+3*L,n*d+3*L))
    C=np.ones((n,n))-np.eye(n);C[w,w]+=n
    H[:n*d,:n*d]=np.kron(C,np.eye(d))
    heads=n*d+np.arange(3)*L
    for a in heads:
        H[a,a]=n-2
        for j in range(n):
            for k in [0,d-1]:
                H[a,j*d+k]=H[j*d+k,a]=1/sqrt(2)
        for j in range(a,a+L-1):H[j,j+1]=H[j+1,j]=1.
    H-=np.eye(len(H))*(n-1)
    # Independent dense Pade exponential, with no symmetry reduction.
    U=la.expm(-1j*tau*H/sqrt(n))
    def W(v):
        y=U@v
        y[heads]*=-1
        return U.conj().T@y
    def P(v):
        y=np.zeros_like(v)
        y[:n*d]=np.tile(v[:n*d].reshape(n,d).mean(axis=0),n)
        return y
    out=[]
    for b in (0,1):
        g=np.zeros(d);g[0]=1/sqrt(2);g[-1]=(-1)**b/sqrt(2)
        v=np.r_[np.kron(np.ones(n)/sqrt(n),g),np.zeros(3*L)]
        y=W(v); branch=P(y) if b else y-P(y)
        out.append((la.norm((U@v)[heads])**2,la.norm(y-branch)**2,la.norm(W(branch)-v)))
    return np.array(out)
def experiment():
    out=['Projected phase readout.  tau = sqrt(n) t.  float64 complex amplitudes.',
         'n     tau(40)            p_head(pi/4)    |tau(40)-tau(80)|  recovery residual(40)']
    for n in [2,3,4,8,32,128,1024]:
        t,p,d=balance(n,40);t2=balance(n,80)[0]
        out.append(f'{n:<5} {t:17.14f}  {p:12.10f}     {abs(t-t2):10.3e}           {d:.3e}')
    out+=['','Full matrices.  Three qubits. Each tail has L=40 sites. Clock from L=80.',
          'n  w   b   head probability    wrong outcome    ||W Q_b W v - v||']
    for n in [2,3,5,8,16]:
        for w in [0,n-1]:
            result=full(n,3,40,w,balance(n,80)[0])
            for b,(p,err,res) in enumerate(result):
                out.append(f'{n:2} {w:2}  {b}   {p:15.12f}      {err:.3e}        {res:.3e}')
    out+=['','Independent unit rays at w.  m=nearest integer to sqrt(12)*n^(3/2).',
          'n    m         P_w(pi/2)    with shift -m/(n-1)   residual upon doubling L']
    for n in [16,64,256,1024,4096,16384]:
        m=round(sqrt(12)*n**1.5)
        def p(L,shift):
            E,_=cut(n,L,'single',m,shift)
            return abs(E(pi/2)[1])**2
        ps=[p(40,s) for s in (0.,-m/(n-1))]
        err=max(abs(p(80,s)-v) for s,v in zip((0.,-m/(n-1)),ps))
        out.append(f'{n:<5} {m:<10} {ps[0]:.9f}      {ps[1]:.9f}             {err:.2e}')
    Path('observations.txt').write_text('\n'.join(out)+'\n')
    print('\n'.join(out))
def figures():
    fig=plt.figure(figsize=(7.3,3.12))
    a=fig.add_axes([.01,.08,.43,.8]);a.set_aspect('equal');a.axis('off')
    a.set_xlim(-.35,3.7);a.set_ylim(-1.55,1.55)
    def line(s,t,c=ink,lw=.9):
        a.add_line(Line2D([s[0],t[0]],[s[1],t[1]],color=c,lw=lw,zorder=1))
    def dot(p,r,c=ink,filled=False):
        a.add_patch(Circle(p,r,facecolor=c if filled else 'white',edgecolor=c,lw=1.1,zorder=4))
    for y in [-.88,0,.88]:
        line((.84,0),(1.85,y),blue,1.45)
        line((1.85,y),(3.35,y))
        for x in [2.38,2.91,3.35]:dot((x,y),.044)
        a.text(3.46,y,r'$\cdots$',va='center',color=gray)
        dot((1.85,y),.095,gold,True)
        dot((1.85,y),.145,gold)
        dot((1.85,y),.083,gold,True)
    line((.84,0),(0,0))
    dot((0,0),.084)
    dot((.84,0),.123,blue,True)
    a.text(.84,-.32,'$s$',ha='center',fontsize=12,color=blue)
    a.text(0,-.32,'$u_w$',ha='center',fontsize=11)
    a.text(1.85,1.18,'phase flip',ha='center',fontsize=8,color=gold)
    a.text(3,-1.27,'unit hopping',ha='center',fontsize=8,color=gray)
    a.text(.67,1.02,r'$\sqrt{N}$',fontsize=10,color=blue)
    line((.9,.89),(1.21,.38),gray,.5)
    ax=fig.add_axes([.546,.2,.427,.638])
    x=np.linspace(0,pi/4,301)
    ax.set_xlim(0,pi/4);ax.set_ylim(0,.82)
    ax.axhline(.5,color=gray,ls=(0,(3,3)),lw=.75)
    ax.plot(x,.75*np.sin(2*x)**2,color=ink,lw=1.3,ls=(0,(4,2)),label='cut')
    for n,c in [(2,blue),(16,gold)]:
        E,_=cut(n,40); p=[abs(E(t)[2])**2 for t in x]
        ax.plot(x,p,color=c,lw=1.5,label=f'$N={n}$')
        ax.scatter([balance(n,40)[0]],[.5],s=19,color=c,zorder=10)
    ax.set_xticks([0,pi/8,pi/4],['0',r'$\pi/8$',r'$\pi/4$'])
    ax.set_yticks([0,.25,.5,.75],['0','¼','½','¾'])
    ax.set_xlabel(r'$\tau=\sqrt{N}\,t$',labelpad=2)
    ax.set_title('Probability at the three entrances',fontsize=9,loc='left',pad=10)
    ax.legend(loc='upper left',frameon=False,fontsize=8,handlelength=1.7)
    for i,(xpos,label) in enumerate([(.012,'A    /    BRIGHT SECTOR'),(.51,'B    /    FIRST CROSSING')]):
        fig.text(xpos,.953,label,fontsize=7.6,fontfamily='DejaVu Sans Mono',color=gray)
    fig.savefig('entrances.pdf');plt.close(fig)
    fig,ax=plt.subplots(figsize=(7.5,2.85));fig.subplots_adjust(left=.075,bottom=.245,right=.98,top=.95)
    x=np.linspace(0,8,800);k=np.sqrt(1+x*x/4)
    ax.plot(x,1/k**2,c=blue,lw=1.7,label='Best over all times')
    ax.plot(x,(np.sin(pi*k/2)/k)**2,c=gold,lw=1.8,label='Original search time')
    ax.set_xlim(0,8);ax.set_ylim(-.02,1.045)
    ax.plot([sqrt(12)]*2,[0,.25],c=gray,lw=.7,ls='--')
    ax.scatter([sqrt(12)]*2,[0,.25],color=[gold,blue],s=19,clip_on=False,zorder=4)
    ax.text(sqrt(12)+.15,.31,'¼',color=blue,fontsize=10)
    ax.set_yticks([0,.25,.5,.75,1],['0','¼','½','¾','1'])
    ax.set_xticks([0,1,2,sqrt(12),5,6,7,8],['0','1','2',r'$2\sqrt{3}$','5','6','7','8'])
    ax.set_xlabel(r'Absolute load difference  $|\delta|$',labelpad=3)
    ax.set_ylabel('Success probability',fontsize=9,labelpad=6)
    ax.legend(frameon=False,fontsize=9,loc='upper right')
    fig.savefig('loads.pdf');plt.close(fig)
if __name__=='__main__':
    experiment()
    figures()
