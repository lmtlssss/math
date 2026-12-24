from pathlib import Path
import re,sys,json
p=Path
doi = '10.5281/zenodo.25603513'
header=p("header.tex").read_text().replace("DOI_FIELD",r"\href{https://doi.org/"+doi+"}{"+doi+"}")
body=p("paper.md").read_text().strip().split('\n\n')[3:]
links=json.loads(p("links.json").read_text())
def prose(x,bib=False):
    parts=re.split(r'(\\\(.*?\\\))',x)
    for j,s in enumerate(parts):
        if j%2:continue
        s=s.replace('&',r'\&').replace('%',r'\%').replace('_',r'\_')
        s=re.sub(r'\*\*(.+?)\*\*',r'\\textbf{\1}',s)
        s=re.sub(r'\*([^*]+?)\*',r'\\emph{\1}',s)
        if not bib:
            s=re.sub(r'\[(\d+)\]',r'\\hyperlink{r\1}{[\1]}',s)
        parts[j]=s
    return ''.join(parts)
out=[header]
for b in body:
    if b=='## Abstract':out.append(r'\begin{abstract}')
    elif b=='## References':
        out.append(r'''\clearpage\section*{References}
\begingroup\small\raggedright
\begin{list}{}{\setlength{\labelwidth}{2.3em}\setlength{\leftmargin}{2.9em}\setlength{\itemsep}{8pt}\setlength{\parsep}{0pt}}''')
    elif b.startswith('## '):
        n,t=b[3:].split('. ',1)
        if n=="1":out.append(r"\end{abstract}")
        if n=="12":out.append(r"\newpage")
        out.append(r'\section{'+prose(t)+'}')
    elif b.startswith('### '):out.append(r'\subsection*{'+prose(b[4:])+'}')
    elif b.startswith('> '):out.append(r'\begin{quote}\itshape '+prose(b[2:]))
    elif b.startswith('~ '):out.append(r'\smallskip\upshape\hfill '+prose(b[2:])+r'\end{quote}')
    elif b.startswith('@@'):
        out.append(p(b[2:]+'.tex').read_text())
    elif b.startswith('['):
        i,b=b[1:].split('] ',1)
        out.append(r'\item[{\hypertarget{r'+i+'}{['+i+r']}}] \href{'+links[int(i)-1]+'}{'+prose(b,True)+'}')
    elif b.startswith(r'\['):out.append(b)
    else:
        if b.startswith('I was explaining this'):out.append(r'\newpage')
        out.append(prose(b))
        if b.startswith('On the plate I drew'):
            out.append(r'\begin{center}\includegraphics[width=\linewidth]{figures/00-cover-4k.png}\end{center}')
out.append(r'''\end{list}\endgroup
\vfill
\noindent\small\sffamily\href{https://github.com/lmtlssss/math/tree/ternary-braiding-of-ordered-dimensions-v1.1.0/mathematics/discrete-mathematics/ternary-braiding-of-ordered-dimensions/lean}{Lean source}\quad /\quad\href{https://research.aquariuslab.org/ternary-braiding-of-ordered-dimensions/}{aquarius lab}\quad /\quad\href{https://zenodo.org/records/25603513}{Archive and plate}\hfill\href{https://doi.org/10.5281/zenodo.25585728}{Previous edition}
\end{document}''')
p("paper.tex").write_text('\n\n'.join(out)+'\n')
