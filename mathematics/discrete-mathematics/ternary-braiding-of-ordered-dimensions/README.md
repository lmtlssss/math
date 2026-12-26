# ternary braiding of ordered dimensions

lean proven solution to distinguishing classically indistinguishable quantum states

🜘lmtlssss🜐 · 26 december 2026 · 1.1.1

[10.5281/zenodo.25668933](https://doi.org/10.5281/zenodo.25668933) · [Read at aquarius♒︎lab](https://research.aquariuslab.org/ternary-braiding-of-ordered-dimensions/) · [Paper](paper.pdf) · [Release](https://github.com/lmtlssss/math/releases/tag/ternary-braiding-of-ordered-dimensions-v1.1.1) · [Proof record](VERIFICATION.md) · [Plate](figures/00-cover-4k.png) · [Previous edition](https://doi.org/10.5281/zenodo.25603513)

§3 keeps the sign on a separate wire and reverses the braid on the original wires.

Give me any one of the threads. I can tell you which way I braided the entire thing from that one thread, give it back to you and you can hand me any other one and ask me again. If you had cut the very same thread out and given me all the rest of them I couldn’t have told you. I give the two preparations, the operation that puts the answer on a thread of your choice and the inverse that returns the preparation intact. I then use the same operation to bind an arbitrary number of walkers with a two-body interaction. Leave any two or more of them, short of the whole group. Given enough room, the probability of finding all the remaining walkers within any fixed distance of one another goes to zero. Now let three threads run to infinity. I get the same answer and the same state back by reversing the phase at the first point of each thread and reversing the walk. I prove the agreement in Lean. Where the threads take hold of the graph determines how well I can find a marked vertex.

[![Four paths of each parity come to a common height at the half turn, then return to their starting heights.](figures/00-cover-4k.png)](figures/00-cover-4k.png)

## Theorem 1

I can hand you one wire after I’ve brought the relation to it. I can hand you the same wire before I’ve done that. Physically I’ve handed you the same thing. In one case you know which of the two states I prepared with absolute certainty and in the other you’ve got a fair coin.

[The two records](lean/Distinguish.lean) · [The inverse](lean/Reversal.lean) · [The decoder](lean/Decoder.lean)

## Theorem 2

I set the pair gate once for $n$ walkers. Keep any $k$ of the labels with $2\leq k<n$ and trace out the rest. For every fixed finite distance $D$, the probability of finding the survivors within diameter $D$ tends to zero. On the ring I take the limit in circumference first, then the limit in time. On the line the intact packet can start at a single site.

[Brunnian states of arbitrary order](lean/Brunnian.lean) · [The pair gate](lean/PairLocal.lean) · [The return](lean/Rigidity.lean)

## Theorem 3

Walk out. Reverse the phase at the three first sites. Walk back. Keep the answer and return the state. One clock works for every mark, wire, sign and register length.

[The infinite paths](lean/Rays.lean) · [Equality of both readings](lean/ThreadTheorem.lean) · [Clock error](lean/Nominal.lean)

## Theorem 4

Give each vertex its own entrances. The difference between the load at the mark and the average load elsewhere controls the limiting search probability. The same calculation bounds every later return.

[Independent entrances](lean/Independent.lean) · [Restoring the clock](lean/Retune.lean) · [Search cost](lean/SearchCost.lean)

## Reproduce

Run `make verify` to check the recorded reports. Use `make lean` to rebuild with Lean 4.35.0. Use `make glean` for the second toolchain after preparing the dependencies. The build and its conditions are in [VERIFICATION.md](VERIFICATION.md).

Run `make experiment` for the [register and walk calculations](experiment/README.md). Run `make plate` with Blender 4.3.2 for the original 3840 × 2160 plate. The typesetter reads paper.md, header.tex, links.json and the three inserts marked with a double at sign. Use `make typeset` to generate paper.tex and typeset the complete paper with XeLaTeX, Latin Modern and Noto Sans Symbols. Use `make paper` to compile paper.tex directly.
