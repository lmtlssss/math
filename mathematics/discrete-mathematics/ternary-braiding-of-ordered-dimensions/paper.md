# ternary braiding of ordered dimensions

Lean proven solution to distinguishing classically indistinguishable quantum states

🜘lmtlssss🜐 · 26 December 2026 · 1.1.2 · 10.5281/zenodo.25673335

## Abstract

Give me any one of the threads. I can tell you which way I braided the entire thing from that one thread, give it back to you and you can hand me any other one and ask me again. If you had cut the very same thread out and given me all the rest of them I couldn’t have told you. I give the two preparations, the operation that puts the answer on a thread of your choice and the inverse that returns the preparation intact. I then use the same operation to bind an arbitrary number of walkers with a two-body interaction. Leave any two or more of them, short of the whole group. Given enough room, the probability of finding all the remaining walkers within any fixed distance of one another goes to zero. Now let three threads run to infinity. I get the same answer and the same state back by reversing the phase at the first point of each thread and reversing the walk. I prove the agreement in Lean. Where the threads take hold of the graph determines how well I can find a marked vertex.

## 1. The thread

> No one can cut through a three-ply cloth!

~ Gilgameš and Huwawa, version A, lines 107–116 [1]

Think of this. Two threads. Try to put them into a braid.

I can hold one end and you can hold the other. We can put equal tension on both ends and if I’m looking at the middle of the thing I can get a fairly good idea of the job we’ve done braiding it. Now take our hands out of the experiment. How much of what I was looking at was you and I standing there holding it?

The whole is as fragile as any of its parts.

Now add a third thread.

You can now reverse the tension. Unravel it or rebraid it at any point, without a knot. If I close the loop, where exactly along the circumference did I leave the end I was holding on to?

I was explaining this to a friend. Count the people in the experiment and then count the threads. Have a look at the passage above. Gilgameš is speaking to Enkidu. There are two of them. In the Standard Babylonian account it’s Enkidu encouraging Gilgameš and the image is a three-ply cord, *ašlu šušlušu* [2]. In Qohelet, one man falls and the other picks him up. Two lie down together and keep warm. Two stand up to an assailant. By the end of the same verse the cord has three strands [3].

Who’s the third fellow?

Plato gives a precise answer to a different question. In the *Timaeus* he puts a third term between two others and then tells you what he expects of it. The first is to the middle as the middle is to the last. Turn it around and read it backwards. A little further on, when he gives the thing depth, he requires two means [4]. The number of terms depends on the work the bond has to do.

Where did I put the relation? I can specify the experiment down to the last operation without having to specify what the thread is made of.

## 2. Hand me any one of them

In *hyper-organization via bijective abilitesophi* I set one wire and tossed a fair coin for each of the others [5]. I could let you read any number of the wires short of the whole arrangement and you’d have independent fair coins. Consider the same two tetrahedra in that paper. Pick a vertex on either one and lower it to the floor. You get the same four points on the floor. This time I’d like to be able to put the height back.

Take three ordered places \(r,s,z\). I’ll leave the first two alone and use each of them once on the third.

\[
(r,s,z)\ \longmapsto\ (r,s,z\oplus r)\ \longmapsto\ (r,s,z\oplus r\oplus s).
\]

On one tetrahedron the third place now reads zero at every vertex. On the other it reads one at every vertex. Ask me for the height of the original point. I take the same two steps backwards and I’ve got it. You can have your answer and I can have my point.

On the plate I drew each of the four possibilities for the first two places at a different radius. Follow any one of the curves through a half turn. At the double collars every curve on one side has come to the same height. Every curve on the other side has come to the opposite height. Follow them the rest of the way around.

You could just as easily have handed me the first place. You could have left the answer distributed over the three of them for as long as you liked.

## 3. What the observer can distinguish

Let \(R\) and \(L\) denote the two directions. On a finite set of \(n\) labels I prepare one of two states, with \(b\) equal to zero or one.

\[
g_b=\frac{|R^n\rangle+(-1)^b|L^n\rangle}{\sqrt 2}.
\]

The classical record here is the list of directions. I give you all of it, with the labels in order. Both preparations give the same law on that record. Any subsequent rule for handling the record has the same input law. I can go considerably further. Pick any proper subset \(S\) of the labels. I’ll give you the quantum state on \(S\). For either sign you receive

\[
\rho_S=\tfrac12\left(|R^S\rangle\langle R^S|+|L^S\rangle\langle L^S|\right).
\]

In each cross term there is at least one discarded label on which the inner product is \(\langle L|R\rangle=0\). Walck and Lyons [6] characterize this ambiguity for the Greenberger–Horne–Zeilinger states. I want the answer and I want the state back.

**Theorem 1.** For every \(n\geq2\) the two preparations agree on the complete classical record and on every proper reduced density matrix. Any chosen wire can carry their distinguishing bit with probability one. After the reading, the inverse restores the original vector exactly.

Use \(L=0,\ R=1\). The normalized Walsh transformation \(H\) has entries \(2^{-n/2}(-1)^{w\cdot c}\). If \(w\) has weight \(j\), then

\[
(Hg_b)(w)=2^{-(n+1)/2}\big((-1)^j+(-1)^b\big).
\]

The two supports are disjoint. XOR every other place into place \(i\). Call that permutation \(P_i\). It is its own inverse. Write \(B_i=P_iH\) for the operation on amplitudes and \(Q_{i,a}\) for selection of answer \(a\) at \(i\). The entire statement about returning the thread is the vector identity

\[
B_i^{-1}Q_{i,a}B_i g_b=\begin{cases}g_b & a=b,\\0 & a\ne b.\end{cases}
\]

Indeed every word of nonzero amplitude now has \(b\) at \(i\). Selection keeps all of those amplitudes or none of them. The inverse undoes the XORs and then the Walsh transformation. This proves the assertion, including its normalization.

Give me one more wire carrying \(y\). After \(B_i\), XOR place \(i\) into \(y\). Now run \(B_i^{-1}\) on the original wires. You get \(g_b\) back and the extra wire holds \(y\oplus b\). Start it at zero and you keep the answer while I hand you the thread again.

If you’re prepared to use up the state you can measure every label in the Walsh basis and add up the answers modulo two. Local discrimination of orthogonal states has a much more general treatment in [7]. What I want to do next requires me to keep the state.

## 4. Tension

Suppose I gave a pair of walkers the job of determining how many other walkers turned up at the same place. I could count them and give the pair the answer. I’d like to see how far I can get by giving the pair the same instruction every time they meet.

Fix the intended order \(n\geq3\). For either \(q=1\) or \(q=2\), put the following phase on the Walsh labels \(r,s\) of a pair.

\[
G_{n,q}(r,s)=\exp\!\left(iq\pi\left(\frac{rs}{2}-\frac{r+s}{4(n-1)}\right)\right).
\]

The direction gate is \(H_4\,\mathrm{diag}(G_{n,q})H_4\), where the subscript gives the dimension. Apply it once to each unordered pair at the same site. All the phases are diagonal in one common basis, even for pairs with a label in common. Their order is immaterial. A lone walker keeps its direction. Now shift every \(R\) one site right and every \(L\) one site left.

The denominator is where I put the tension. Each walker has \(n-1\) other walkers to meet. Each meeting supplies one share. After a loss I leave the denominator exactly where it was.

I use the commuting phase operation from *pulsar* [8]. Let the other three binary places in the 32-mode block range freely. Repeating the four phases on their eight labels gives

\[
H_{32}\,\mathrm{diag}_{r,s,z}(G_{n,q}(r,s))H_{32}
=\big(H_4\,\mathrm{diag}(G_{n,q})H_4\big)\otimes I_8 .
\]

The two Walsh transformations on the last three places cancel. Negate the phases and you have the inverse. The proof checks the pair operation on every spectator configuration, the product over all contacts and the unitary walk on square-summable amplitudes.

## 5. How many turned up?

Let \(m\) walkers occupy one site. Let \(j\) of their Walsh labels be one. There are \(\binom j2\) pairs of ones and \(m-1\) occurrences of each label in the list of pairs. The product at that site has argument

\[
\Phi_m(j)=q\pi\left(\frac12\binom j2-\frac{(m-1)j}{4(n-1)}\right).
\]

The useful comparison skips a place.

\[
\Phi_m(j+2)-\Phi_m(j)=q\pi\left(j+\frac{n-m}{2(n-1)}\right).
\]

Write \(A_m\) for the span of the two aligned directions. In the Walsh basis, an aligned vector has one constant amplitude on the even words and another on the odd words. Each nonzero part must have the same multiplier throughout its parity class if the result is to be aligned.

At \(m=n\) and \(q=1\) the even multiplier is one. Compare weights one and three and the odd part fails. At \(q=2\) both parts return. Their multipliers are \(1\) and \(-i\). With \(X\) the exchange of the two directions, the entire contact operation is

\[
C_n=e^{-i\pi/4}\exp\!\left(\frac{i\pi}{4}X^{\otimes n}\right)
=B_i^{-1}\,\mathrm{diag}_i(1,-i)\,B_i.
\]

I can use the very same wire I asked you to hand me a moment ago. Instead of reading it I put a quarter turn on one answer and give it back.

For \(2\leq m<n\) the extra quantity \(q(n-m)/(2(n-1))\) lies strictly between zero and one. Weights zero and two disagree. So do weights one and three whenever both occur. Thus at \(3\leq m<n\) only the zero vector can be aligned both before and after the collision. At \(m=2\) the odd class has only weight one. The whole exception is the line through \((|RR\rangle-|LL\rangle)/\sqrt2\). With the other walkers present, the two directions of this pair have opposite amplitudes for each fixed configuration of the others. The statement holds separately on entry and on exit.

## 6. Removing a thread

Markiewicz, Karczewski and Kurzyński ask in the last paragraph of §6 of *Borromean states in discrete-time quantum walks* whether a change to their pair interaction can give arbitrary Brunnian states [9]. I keep their contact rule and their shift. The change is the phase in §4.

**Theorem 2.** For every \(n\geq3\) the choice \(q=1\) gives a normalized eigenstate of eigenvalue one on a ring of any positive size \(d\),

\[
|B_{n,d}\rangle=\frac1{\sqrt d}\sum_{x\in\mathbb Z/d\mathbb Z}|x^n\rangle\otimes g_0 .
\]

Keep any \(k\) of the labels, \(2\leq k<n\), and trace out the others. Evolve the survivors with the same pair gate. For every fixed finite distance \(D\geq0\),

\[
\lim_{t\to\infty}\lim_{d\to\infty}
\Pr\{\max_{i,j}\mathrm{dist}_d(X_i(t),X_j(t))\leq D\}=0 .
\]

For \(q=2\), every normalized square-summable packet on coincident sites and aligned directions stays coincident on the infinite line. The same loss conclusion holds there with the time limit alone.

At full contact the first coin fixes \(g_0\). Translating a uniform sum around the ring in either direction leaves it unchanged. The second coin preserves the aligned plane at each occupied site. Shifting either aligned direction carries the entire group with it. These statements iterate.

Take a single label out of the ring state. It carried both the site and the direction. Two distinct terms disagree on at least one of those coordinates of that label. The partial trace therefore gives, for any proper surviving set,

\[
\rho_{k,d}=\frac1{2d}\sum_{x,c}|x^k,c^k\rangle\langle x^k,c^k|.
\]

For a packet with amplitudes \(u(x,c)\) the weights are \(|u(x,c)|^2\). In either case it suffices to evolve one aligned direction from one site and then average the two answers with their respective weights. Translation of the starting site leaves the diameter unchanged. At time \(t\) the line and ring answers agree exactly for \(d>4t+2\). All paths lie between \(-t\) and \(t\) relative to the starting site and every possible difference is shorter than half that circumference.

There’s a fairly expensive mistake you can make here. Four walkers can leave as two pairs, turn around and come back. If I ask at the end of each step whether they’re still together and throw out every other answer, I’ve thrown out the return trip. The rest of the proof lets them come back as often as they like.

## 7. Take the whole street with you

Start the survivors at zero. Write each physical position as \(2x_i-t\). A left step leaves \(x_i\) alone and a right step adds one. Equality of positions is unchanged. Let \(f_t(x,c)\) be the incoming amplitude and \(g_t(x,c)\) the outgoing amplitude before the shift. Write \(v(c)_i=1\) for a right mover and zero otherwise. Then

\[
g_t(x,\cdot)=C_x f_t(x,\cdot),\qquad f_{t+1}(x+v(c),c)=g_t(x,c).
\]

Fix a relative arrangement \(x\) and a coin word \(c\). Its total probability, wherever along the street you find it, is

\[
M_t(x,c)=\sum_{a\in\mathbb Z}|f_t(x+a\mathbf1,c)|^2 .
\]

Here’s the difficulty. Every house on the street could empty out and I could still have everybody on the street. I want to read that entire sum at one house.

Choose any finite list of complex weights \(h(a)\) with \(\sum_a|h(a)|^2\leq1\). Apply it to every translate of the walk.

\[
(W_h f_t)(y,e)=\sum_a h(a)f_t(y+a\mathbf1,e).
\]

The operation commutes with the collision and the shift. At time zero the different translates of the starting contact are orthogonal. Consequently the whole new walk has squared norm at most one at every time. At a particular coordinate Cauchy–Schwarz gives \(|(W_h f_t)(y,e)|^2\leq M_t(y,e)\), with the same bound for outgoing amplitudes using their own mass.

Now take \(h(a)=\overline{f_t(x+a\mathbf1,c)}\). The list is finite by finite propagation. Its squared norm is at most one and

\[
(W_h f_t)(x,c)=M_t(x,c).
\]

I get the probability itself as an amplitude. I’m free to choose a different list at every observation time. I keep that list fixed as I follow the walk forwards and backwards from that time.

## 8. The first walker

A lone leftmost walker pointing right is impossible. Go back one step. Any companion at its previous site would have arrived beside it or to its left. It was alone then too, and a lone coin is unchanged. Continue back to the initial contact. The same argument excludes a lone rightmost walker pointing left.

Fix two distinct labels \(i,j\). Consider the event that \(i\) is alone on the left, points left, and \(x_j-x_i\geq B\). The coin preserves its total probability. The walker at \(i\) keeps its direction and the coin on the others preserves their norm. The shift can only increase this probability. The increments of a bounded increasing sequence tend to zero.

Suppose \(i\) is alone on the left and points left while \(j\) points right. Put the threshold just past their present gap. All translates of this outgoing configuration enter the event together at the next step. Their mass is bounded by one increment. For the incoming configuration put the threshold at its present gap. Its predecessor had a smaller gap. Again the whole translated mass is bounded by one increment.

It follows that in any pointwise limit of the weighted walks at late times, a lone left edge permits only the all-left word on entry and exit. If the rightmost walker is alone that word is impossible too. Otherwise apply §5 at the rightmost group. A group of three or more has zero amplitude. A pair would require the opposite branch as well. That branch has a right mover and has already vanished.

## 9. A return at the same instant

Suppose some \(M_t(x,c)\) stays above a positive number along a sequence of times tending to infinity. At each of those times use the weights in §7. Each amplitude belongs to the closed unit disk. There are countably many coordinates and integer time offsets. Compactness of their product gives a subsequence converging at all of them at once.

Call the limits \(z_s\) on entry and \(w_s\) on exit, for \(s\in\mathbb Z\). Every fixed offset eventually lies within the walk. The collision is a finite continuous linear map at a given position and the shift is a permutation. Both equations in §7 pass to the limit. Each finite sum of squared moduli is at most one, so the limits are square-summable. The chosen coordinate at offset zero is nonzero.

Take the smallest occupancy \(m\) of the leftmost site anywhere in this limiting orbit at a nonzero position tuple. The coin is invertible there. Entry and exit have the same nonzero position tuples. By §8, \(m\geq2\).

A mixed incoming word at this edge would have brought its right movers from the preceding site on the left. They were the entire leftmost group there, of smaller size. A mixed outgoing word would leave just its left movers behind, also a smaller group. Both amplitudes vanish. By §5 we are left with a pair.

Fix the labels of the pair, the time, the positions and every coin of the rest. Choose a nonzero outgoing left branch at a site \(a\). Its amplitude is \(A\). Shift once. The pair is still alone at the left edge, since in these coordinates its site has stayed put. The incoming right branch at the new tuple has amplitude \(-A\).

Follow that right branch backwards through the shift. The other walkers go back to their old positions. The pair goes back to \(a-1\). We’re at the very same time we started from. Change the outgoing right branch to the outgoing left branch there. Its amplitude is \(A\) again.

\[
w_s(a,a,\ldots\,;LL,\ldots)=w_s(a-1,a-1,\ldots\,;LL,\ldots).
\]

I can do this as many times as I please without advancing the clock. The positions are distinct and the amplitude is unchanged. Square summability forces \(A=0\). This works just as well when the pair is all that’s left.

Consequently \(M_t(x,c)\) tends to zero for each relative arrangement. Set one position to zero. For bounded diameter there are only finitely many remaining arrangements and coin words. Their sum tends to zero. The exact ring comparison and the packet weights in §6 finish the proof.

## 10. Where I left the end

I can hand you one wire after I’ve brought the relation to it. I can hand you the same wire before I’ve done that. Physically I’ve handed you the same thing. In one case you know which of the two states I prepared with absolute certainty and in the other you’ve got a fair coin.

Take the reading, run the operation backwards and give me back the wire. Now ask me where the answer is.

I can hand you any one of them.

## 11. Where the thread takes hold

How long a thread did I just hand you?

Give it a first point. Let it go on forever. Put two more beside it and let them go on forever too. I’ll bring one of the two preparations from §3 to the first point of each thread. You can change the sign of the amplitude at those three points. How far down the threads will you have to follow the state to get it back?

Xie and Tamon attach an infinite path to a graph and ask what becomes of a search on the graph. In §VI they ask about several paths and more general operators along them [10]. I want to use the place where a path takes hold of the graph to ask the question I asked you at the beginning of the paper.

I’ll keep \(n\) for the number of wires. Give the complete graph \(N\geq2\) vertices. Mark any one of them \(w\). Write

\[
s=N^{-1/2}\sum_v\ket v,\qquad Jg=(s\otimes g,0),\qquad \psi_b=Jg_b.
\]

The zero is the initial amplitude on the paths. Each step from one site to the next has weight one in either direction. Put potential \(N-2\) on the first site \(a_j\) of each path and zero elsewhere on the paths. Call their direct sum \(D\). I use the Hamiltonian

\[
\begin{aligned}
 A&=A(K_N)+N\prj w,&
 V&=\sum_{j=1}^3\sum_v\ket{a_j}(\bra v\otimes\bra{g_0}),\\
 H&=\begin{pmatrix}A\otimes I&V^\dagger\\V&D\end{pmatrix},&
 U(t)&=\exp(-itH).
\end{aligned}
\]

Take one vertex and one entrance. There’s an amplitude \(1/\sqrt2\) from the word with every wire pointing right. There’s an amplitude \(1/\sqrt2\) from the word with every wire pointing left. I’ve given the two words the same place to arrive. Add their amplitudes with the sign I gave them in §3. For one preparation the entrance is open. For the other the two contributions cancel at every vertex.

If I gave the two words different entrances and read which entrance they used, you could tell me which word came in. What could you tell me about the sign?

### The same reading

Let \(F\) project onto the three first sites. Let \(P=(\prj s\otimes I)\oplus0\) select the uniform mode of the graph. Call the two answers \(Q_1=P\) and \(Q_0=I-P\). Walk out, reverse the phase on the first sites and walk back. I use the reflection from amplitude amplification [11] and conjugate it by the walk.

\[
 W(t)=U(t)^\dagger(I-2F)U(t).
\]

**Theorem 3.** For every \(N\geq2\) there is a single time \(0<t_*<\pi/(4\sqrt N)\) that works for every mark, every \(n\geq2\), every wire \(i\) and both signs. With \(W=W(t_*)\), the two experiments agree on the entire vector in each answer branch.

\[
\boxed{\displaystyle WQ_aWJg_b=J B_i^{-1}Q_{i,a}B_i g_b
=\begin{cases}Jg_b & a=b,\\0 & a\ne b.\end{cases}}
\]

Keep the answer. Apply \(W\) once more. That last \(W\) is the one on the left in the equation. You’ve used the forward walk twice and its inverse twice. The test in the middle asks a single question. Did the state come back to the uniform mode? Leave everything else in that subspace alone.

Put \(p(t)=\norm{FU(t)\psi_0}^2\). Only \(g_0\) couples to the paths. The part of the launch space available to that preparation is the line through \(\psi_0\). Taking the inner product with \(\psi_0\) gives

\[
 PW(t)\psi_0=(1-2p(t))\psi_0,\qquad W(t)\psi_1=\psi_1.
\]

I want exactly half the probability at the three first sites. The half I turn around then cancels the half I leave alone in the amplitude for coming home. The other sign comes home with certainty. Since \(W^2=I\), this proves the formula as soon as I find the half.

## 12. How much of the thread

Cut all three threads just beyond the first site. Use the directions

\[
 u_w=\frac{\ket w-s/\sqrt N}{\sqrt{1-1/N}},\qquad
 h=\frac{\ket{a_1}+\ket{a_2}+\ket{a_3}}{\sqrt3}.
\]

In the order \(\psi_0,u_w\otimes g_0,h\), subtract \((N-1)I\). The cut generator on these three directions is

\[
 M=\begin{pmatrix}1&\sqrt{N-1}&\sqrt{3N}\\
 \sqrt{N-1}&-1&0\\ \sqrt{3N}&0&-1\end{pmatrix}.
\]

Indeed \(A(K_N)=N\prj s-I\), and each entrance receives \(\sqrt N\) from the uniform mode. Multiplication gives \(M^2\psi_0=4N\psi_0\). Sum the even and odd powers separately. The amplitude at \(h\) is \(-i(\sqrt3/2)\sin(2\sqrt N\,t)\) in this frame.

@@entrances

Put the three threads back. Between the three first sites and their three successors the coupling has norm one. Start the full and cut walks together. Subtract their equations and integrate with the full unitary propagator. For \(0\leq u\leq t_0=\pi/(4\sqrt N)\) the norm beyond the cut is at most

\[
 \int_0^u\frac{\sqrt3}{2}\sin(2\sqrt N\,v)\,dv.
\]

To change the reading, anything that went out through the cut has to come back through it. Now integrate the equation on the retained sites with the cut propagator. The exterior amplitude just bounded is its source. The error on those sites at any time up to \(t_0\) is at most

\[
 \frac{\sqrt3}{2}\int_0^{t_0}(t_0-v)\sin(2\sqrt N\,v)\,dv
 =\frac{\sqrt3(\pi/2-1)}{8N}=\frac cN.
\]

At \(N=2\) the remaining amplitude modulus at \(h\) already exceeds \(0.804\). It only improves with \(N\). The probability on the entrances starts at zero and ends above a half. Continuity gives \(t_*\). A permutation of the vertices takes any mark to any other and fixes both \(s\) and the entrances. The two sign sectors and the paths have the same equations for every register length. This proves Theorem 3.

### What the third thread does

Keep the weights and use \(k\) entrances. Replace \(\sqrt{3N}\) by \(\sqrt{kN}\) in \(M\). The frequency becomes \(\sqrt{(k+1)N}\). At the first cut maximum the same two integrations leave at least

\[
 \sqrt{\frac{k}{k+1}}\left(1-\frac{\pi/2-1}{(k+1)N}\right)
\]

in amplitude modulus. Two entrances already clear \(1/\sqrt2\) for \(N\geq2\). Three are the unique number of equally coupled entrances that double the frequency of the bare search in the cut system.

If you set the clock a little early or a little late, put \(p(t)=1/2+\varepsilon\). The wrong answer has probability \(4\varepsilon^2\) for \(g_0\) and zero for \(g_1\). Even if you set the clock by the cut threads, at \(t_c=\arcsin(\sqrt{2/3})/(2\sqrt N)\), the entrance vector changes by at most \(c/N\). Its squared norm changes by at most \(2c/N\). The error probability is at most \(16c^2/N^2\).

There’s a distinction here I want to keep. In §3 I brought the sign to a wire of your choice. Here I gave both complete words access to the same three points. In either case I can return the preparation I promised you. If you give me a coherent superposition of the two signs and keep a classical record of the answer, the measurement removes the coherence between them.

## 13. Move the same threads

I’m going to leave every thread the same length. I’ll leave the number of threads alone too. All I’m going to do is move the ends that take hold of the graph.

First take the register away. Give me \(s\) on the graph, zero outside and the same marked potential \(N\). I now want to find the mark. Write \(p_w(t)=|\langle w|U(t)s\rangle|^2\), identifying core vectors with their extensions by zero. The Hamiltonian has blocks \(A,V^\dagger,V,D\). In this section \(V\) takes a vertex to the exterior. It can send different vertices to different entrances.

The bare search [12] takes \(T=\pi/(2\sqrt N)\) in these units. Subtract \((N-1)I\) throughout. On the bare graph the new generator takes \(s\) to \(\sqrt N\ket w\) and \(\ket w\) to \(\sqrt N s\). So the bare orbit is

\[
 f(t)=\cos(\sqrt N\,t)s-i\sin(\sqrt N\,t)\ket w.
\]

Give the exterior a self-adjoint generator and use a bounded coupling. All I need of the adjoint walk here are its two derivatives on the launch and target vectors. Differentiate \(U(t)^\dagger f(t)\) in the same frame. The norm of its derivative is \(\norm{Vf(t)}\). The sine and cosine are nonnegative up to \(T\) and each integrates to \(1/\sqrt N\). The distance to the bare final vector is at most \((\norm{Vs}+\norm{V\ket w})/\sqrt N\). Project away from the mark and square.

\[
 \boxed{\displaystyle 1-p_w(T)\leq
 \frac{(\norm{Vs}+\norm{V\ket w})^2}{N}.}
\]

Attach one ordinary unit path to every vertex. Both norms are one. I’ve attached \(N\) infinite paths and the probability of missing the mark is at most \(4/N\). You can change the bounded self-adjoint dynamics beyond those entrances and keep this estimate.

### The difference that survives

Now give vertex \(v\) its own entrances. The columns \(V\ket v\) are orthogonal. Write \(m_v=\norm{V\ket v}^2\). For unit edges to distinct first sites this is the number of paths at \(v\). Let

\[
 \bar m=\frac{\sum_{v\ne w}m_v}{N-1},\qquad
 \delta_N=\frac{m_w-\bar m}{N^{3/2}},\qquad
 \omega=\sqrt{1+\delta^2/4}.
\]

**Theorem 4.** Suppose \(\max_v m_v=O(N^{3/2})\), \(\norm D=o(N)\) and \(\delta_N\to\delta\). With the original marked potential, uniformly on bounded intervals of scaled time \(\tau\geq0\),

\[
 p_w(\tau/\sqrt N)=\frac{\sin^2(\omega\tau)}{\omega^2}+o(1),
 \qquad \sup_{t\geq0}p_w(t)=\frac1{\omega^2}+o(1).
\]

The first formula tells you what happens if you set your clock. The second tells you how well you could have done if I’d let you wait as long as you liked.

Let \(u\) be the normalized sum of the unmarked vertices. In this argument \(P\) projects onto the plane through \(u\) and \(\ket w\) in the core. Put \(Q=I-P\). Compress \(A+V^\dagger V/N\) to that plane and call the result \(K\). The diagonal entries of \(A\) in this basis are \(N-2,N\). The off-diagonal entry is \(\sqrt{N-1}\). The squared couplings of the two directions are \(\bar m,m_w\) and their cross term vanishes. Thus

\[
 \frac{K-(N-1)I}{\sqrt N}=
 \begin{pmatrix}
 -1/\sqrt N+\bar m/N^{3/2}&\sqrt{1-1/N}\\
 \sqrt{1-1/N}&1/\sqrt N+m_w/N^{3/2}
 \end{pmatrix}.
\]

Subtract the mean of the diagonal entries. This only changes the common phase. Put \(h_N=\sqrt{1-1/N}\) and \(d_N=1/\sqrt N+\delta_N/2\). The resulting matrix has diagonal \(-d_N,d_N\) and off-diagonal \(h_N\). Its square is \(\omega_N^2 I\), where \(\omega_N^2=h_N^2+d_N^2\). From \(u\) to \(\ket w\) its transition probability is \(h_N^2\sin^2(\omega_N\tau)/\omega_N^2\).

### Putting the rest of the state back

Why am I entitled to do this calculation in two dimensions?

For each normalized eigenvector \(v\) of \(K\) with eigenvalue \(\lambda\), put

\[
 y=(\lambda I-D)^{-1}Vv,\qquad
 z=(\lambda+1)^{-1}QV^\dagger y,\qquad q=(v+z,y).
\]

Both eigenvalues are \(N+O(\sqrt N)\). For large \(N\), the inverse exists and has norm at most \(1/(\lambda-\norm D)\). Orthogonality of the columns gives \(\norm V^2=\max_v m_v\). Consequently \(\norm y=O(N^{-1/4})\) and \(\norm z=O(N^{-1/2})\). The identity \(AQ=-Q\) removes the core error perpendicular to the plane. Multiplication of the two blocks gives the exact residual

\[
 r=(H-\lambda I)q=\big(PV^\dagger(y-Vv/N),\,Vz\big).
\]

Use \((\lambda I-D)^{-1}-I/N=(\lambda I-D)^{-1}((N-\lambda)I+D)/N\). The difference is \(o(1/N)\) in operator norm. The first component is therefore \(o(\sqrt N)\) and the second is \(O(N^{1/4})\). For \(t\geq0\), integration of the residual gives

\[
 \norm{U(t)v-e^{-it\lambda}v}\leq2\norm{v-q}+t\norm r.
\]

Both errors vanish uniformly for \(t\leq C/\sqrt N\) with any fixed \(C\). Also \(s=\sqrt{1-1/N}\,u+\ket w/\sqrt N\). The expression on the plane now gives the first formula.

The factor of \(t\) in that estimate matters. I just offered to let you wait forever.

Write \(q_\pm,r_\pm\) for the two lifts and their residuals. Commute \(H\) through \(U(t)\) and move it across the inner product. At every time,

\[
 (\lambda_+-\lambda_-)\langle q_+,U(t)q_-\rangle
 =\langle q_+,U(t)r_-\rangle-\langle r_+,U(t)q_-\rangle .
\]

The gap is \(2\sqrt N\,\omega_N\geq2\sqrt{N-1}\). Cauchy–Schwarz bounds the right side by \(o(\sqrt N)\) independently of time. Replace the lifts by the two original vectors at a cost of \(o(1)\). Both cross terms vanish uniformly. Each diagonal transition has modulus at most one. By taking the off-diagonal entries of \((K-\lambda_\mp I)/(\lambda_\pm-\lambda_\mp)\), the two remaining weights have sum of moduli

\[
 \sum_{\sigma=\pm}\left|\langle w|v_\sigma\rangle\langle v_\sigma|u\rangle\right|
 =\frac{2\sqrt{N-1}}{\lambda_+-\lambda_-}=\frac1\omega+o(1).
\]

Square this bound. The first formula attains its limit at \(\tau=\pi/(2\omega)\). This proves the second formula.

@@loads

Take the nearest integer to \(2\sqrt3\,N^{3/2}\) paths. Give them all to the marked vertex. At the original time the probability of finding the mark tends to zero. Read it in half the time and it tends to a quarter. That quarter is the best you can do at any time in the limit.

Pick up the same ends and distribute them as evenly as possible over the graph. Now the two loads differ by at most one. At the original time the probability tends to one.

## 14. Put the clock back

There’s something peculiar about that quarter. The exterior part of each lifted vector has norm \(O(N^{-1/4})\). I can make it as small as you please and still lose three quarters of the best probability I had.

Put all \(m\) paths at \(w\). Leave them there. Change just the marked potential from \(N\) to \(N-m/(N-1)\).

Write \(E=N-1,\ h=V\ket w,\ d=Dh\). In the frame with \(EI\) subtracted, call the corrected generator \(G\). Give the target its first exterior component, \(q=\ket w+h/E\). Then

\[
 \begin{aligned}
 Gs-\sqrt N\,q&=-\frac{h+m\ket w}{\sqrt N\,E},\\
 Gq-\sqrt N\,s&=\frac dE .
 \end{aligned}
\]

Indeed \(Gh=m\ket w+d-Eh\). Its first term cancels the change I made at the mark. Repeat the integrations of sine and cosine in §13 with \(q\) in place of \(\ket w\). Pay the distance \(\norm h/E\) to put the target back on the graph. At the original time this gives

\[
 \norm{e^{-iTG}s+i\ket w}\leq
 \frac{\norm h+m}{NE}+\frac{\norm d}{\sqrt N\,E}+\frac{\norm h}E.
\]

Since \(\norm h=\sqrt m\) and \(\norm d\leq\norm D\sqrt m\), a bounded family of exterior generators permits \(m=o(N^2)\) with success tending to one. You need the load to set the potential.

### Let it run

You might have thought you could wait for a return from the paths. Here’s an estimate for the original potential when \(N>2\) and \(m>0\). Set \(a=N-2,\ g=\sqrt{N-1}\) and subtract \(aI\) from the uncorrected Hamiltonian. Call it \(G_0\). Then

\[
 G_0u=g\ket w,\qquad
 G_0(\ket w+h/a)=(2+m/a)\ket w+gu+d/a .
\]

Start at \(u\). The norm of \(G_0e^{-itG_0}u\) is \(g\) at every time. Take the inner product of the second equation with the moving state. Move \(G_0\) across the inner product. The right side gives the marked amplitude multiplied by \(2+m/a\), up to an error of at most \(g+\norm d/a\). The left side has modulus at most \(g(1+\sqrt m/a)\). With \(\norm D\leq B\), restore the uniform start and obtain

\[
 |\langle w|e^{-itG_0}s\rangle|
 \leq \frac{2ga}{m}+\frac{g+B}{\sqrt m}+\frac1{\sqrt N}.
\]

When \(m/N^{3/2}\to\infty\) and \(B\) stays bounded, every term vanishes. This holds for every choice of the reading time.

### What the clock costs

Identifying a mark and reading the sign in §11 are different experiments. For a search, take a common bounded self-adjoint driver, a common normalized input and a marked term \(\gamma\prj w\). Call the unmarked state \(\phi(t)\) and the marked states \(\psi_w(t)\). In the frame of each marked evolution the difference starts at zero. Its derivative has norm \(|\gamma|\,|\langle w|\phi(t)\rangle|\). Sum the squares over the marks. Orthogonality bounds the sum by \(|\gamma|^2\).

Integrate in the direct sum of those spaces. The distances together have Euclidean norm at most \(|\gamma|T\). The unmarked amplitudes together have norm at most one. Thus

\[
 \sqrt{\sum_w|\langle w|\psi_w(T)\rangle|^2}\leq1+|\gamma|T.
\]

A guarantee \(p\) for every mark costs \(|\gamma|T\geq\sqrt{Np}-1\). In our units the bare marked potential is \(N\), so the bare time costs \(\pi\sqrt N/2\) in this product. In the sign experiment I can set the clock without ever finding out which vertex you marked.

### At the bench

I used the complete eight-word register for three wires. I set the clock using eighty sites per path. Then I halved the length of every path and ran the full matrix calculation with that same clock. I kept both signs and two positions of the mark at each of \(N=2,3,5,8,16\).

@@clock

In those twenty runs the largest distance between the recovered branch and the input was \(2.106\times10^{-15}\) to four significant figures. The calculation uses finite paths. The proof in §12 lets each of them go on forever.

In qbit I used both signs at nine register lengths from two through 65,536. I changed the phase on one wire. The parity reversed. I did it again. The parity came back. The two direction words were the same throughout.

### The Lean record

Theorems 1 and 2 are in *Distinguish*, *Reversal* and *Brunnian*. I give the proof of Theorem 3 in *ThreadTheorem*. Its only hypothesis is \(2\leq N\). I index each path by the natural numbers. The proof builds the generator on square-summable amplitudes in the two sign sectors and the three paths. The readout on the nested register uses the same permutation and Walsh transformation as §3. The conclusion compares both answer branches before normalization.

Theorem 4 is in *Independent*. The proof starts with the graph, its exterior and the columns of the coupling. It derives the two effective directions and the error at each of them. This is where I need two estimates. One keeps the clock accurate over a bounded interval. The other holds for all time.

## 15. Give me back the thread

When I asked you to hold the other end I was standing there holding this one. There were two of us in the experiment before I’d put a single turn in the thread.

This time I’ve given you three threads. Each of them goes on forever. You can change the phase at the first point of each one. You can have the answer in your hand and I can have the entire preparation back in mine.

Which one of us went to the other end?

## References

[1] *Gilgameš and Huwawa*, version A, lines 107–116. Electronic Text Corpus of Sumerian Literature, University of Oxford, 1.8.1.5. Translation and Sumerian text.

[2] Andrew R. George. *The Gilgameš epic at Ugarit*. Aula Orientalis 25 (2007), 237–254, especially p. 249. Standard Babylonian V 71–77 and the three-ply cord at V 76 in the numbering used there.

[3] *Qohelet* (Ecclesiastes) 4:9–12. Hebrew text, Sefaria. The image in verse 12 concerns the strength of companionship.

[4] Plato. *Timaeus* 31b–32c. Greek text and translation by R. G. Bury. The account of proportion continues into the distinction between plane and solid.

[5] lmtlssss. *hyper-organization via bijective abilitesophi*. Version 1.2.0, 2026. DOI 10.5281/zenodo.25540219.

[6] Scott N. Walck and David W. Lyons. *Only n-Qubit Greenberger-Horne-Zeilinger States are Undetermined by their Reduced Density Matrices*. Physical Review Letters 100, 050501 (2008).

[7] Jonathan Walgate, Anthony J. Short, Lucien Hardy and Vlatko Vedral. *Local Distinguishability of Multipartite Orthogonal Quantum States*. Physical Review Letters 85, 4972–4975 (2000).

[8] aquarius lab. *pulsar*, §8. Commuting Walsh–Hadamard phases on 32 modes.

[9] Marcin Markiewicz, Marcin Karczewski and Paweł Kurzyński. *Borromean states in discrete-time quantum walks*. Quantum 5, 523 (2021). Sections 2, 3 and 6. DOI 10.22331/q-2021-08-16-523.

[10] Weichen Xie and Christino Tamon. *Optimality of spatial search in graphs with infinite tail*. Physical Review A 107, 032416 (2023). §VI. DOI 10.1103/PhysRevA.107.032416.

[11] Gilles Brassard, Peter Høyer, Michele Mosca and Alain Tapp. *Quantum Amplitude Amplification and Estimation*. Contemporary Mathematics 305 (2002), 53–74. arXiv:quant-ph/0005055.

[12] Edward Farhi and Sam Gutmann. *An Analog Analogue of a Digital Quantum Computation*. Physical Review A 57, 2403–2406 (1998). arXiv:quant-ph/9612026.
