# hyper-organization via bijective abilitesophi

proof of the tight quantum query complexity of Shannon entropy estimation at fixed additive precision

**🜘lmtlssss🜐 · 26 December 2026 · 1.2.2**

[Read at aquarius♒︎lab](https://research.aquariuslab.org/hyper-organization-via-bijective-abilitesophi/) · [paper](paper.pdf) · [10.5281/zenodo.25673334](https://doi.org/10.5281/zenodo.25673334) · [Release](https://github.com/lmtlssss/math/releases/tag/hyper-organization-via-bijective-abilitesophi-v1.2.2)

§3 compares the complete deficit profile of the two tetrahedra with the parity of a single address.

I set one wire and toss a fair coin for each of the others. I can arrange the wires reversibly so that you can leave any one of them out and read independent fair coins on all the rest. One complete reading tells you which way I set the first wire. I ask how far a relation can travel in this sense, then how often I have to let you back into the machine to read a single number. For Shannon entropy I get two prices for the reading. One comes from a small share of the probability divided among many places. The other comes from moving the share itself. I get $\Theta(\sqrt{N/\varepsilon}+(\ln N)/\varepsilon)$ queries for an error of $\varepsilon$ bits on $N$ labels. The proof in Lean begins with a blank register and ends with the probability of reading the right interval.

[![The four even and four odd vertices of a cube project onto the same square.](figures/00-cover-4k.png)](figures/00-cover-4k.png)

## Theorem 4

For $N\ge 2$ labels and $0<\varepsilon\le 1/32$ bits, $Q(N,\varepsilon)$ counts the least worst-case number of queries that estimate Shannon entropy with probability at least $2/3$ of being within $\varepsilon$ bits. One query applies the purification unitary $U$ or its inverse $U^\dagger$. At fixed $\varepsilon$ the bound is $\Theta(\sqrt N)$.

Write $R=\sqrt{N/\varepsilon}+(\ln N)/\varepsilon$. The formal proof gives $2^{-119}R\le Q\le240000004R$. I’ve left the constants in so that you can see where the two variables enter. You can change the number of labels, the accuracy and the dimension of the second register without changing either constant.

[Abilitesophi.Plain.shannon](lean/JointPrice.lean) · [Lean 4.35.0](VERIFICATION.md) · [Audit](evidence/lean_axioms.txt)

## The experiment

Fix one wire. Prepare the other wires independently with fair coins. Take the parity of each marked wire and its fresh neighbour, keep the neighbour and mark both. The joint entropy of the machine stays fixed. The number of wires you need to read together to recover the setting grows at every layer.

At ten wires the two arrangements reach the far end in four layers and nine layers respectively. Reversing either circuit brings the setting back to one wire.

## Reproduce

Run `make verify` with Python 3.10 or later and `make lean` with Lean 4.35.0. Build the paper with `make paper` using XeLaTeX, Latin Modern and Noto Sans Symbols. Run `make plate` with Blender 5.3.1 to rebuild the separate plate.
