# ternary braiding of ordered dimensions

lean proven solution to distinguishing classically indistinguishable quantum states

**🜘lmtlssss🜐 · 23 December 2026 · Version 1.0.0**

[Read at aquarius♒︎lab](https://research.aquariuslab.org/ternary-braiding-of-ordered-dimensions/) · [Paper](https://zenodo.org/api/records/25585728/files/paper.pdf/content) · [DOI](https://doi.org/10.5281/zenodo.25585728) · [Release](https://github.com/lmtlssss/math/releases/tag/ternary-braiding-of-ordered-dimensions-v1.0.0)

Give me any one of the threads. I can tell you which way I braided the entire thing from that one thread, give it back to you and you can hand me any other one and ask me again. If you had cut the very same thread out and given me all the rest of them I couldn’t have told you. I give the two preparations, the operation that puts the answer on a thread of your choice and the inverse that returns the preparation intact. I then use the same operation to bind an arbitrary number of walkers with a two-body interaction. Leave any two or more of them, short of the whole group. Given enough room, the probability of finding all the remaining walkers within any fixed distance of one another goes to zero. I prove both results in Lean.

[![Four paths of each parity come to a common height at the half turn, then return to their starting heights.](figures/00-cover-4k.png)](figures/00-cover-4k.png)

## Theorem 1

I can hand you one wire after I’ve brought the relation to it. I can hand you the same wire before I’ve done that. Physically I’ve handed you the same thing. In one case you know which of the two states I prepared with absolute certainty and in the other you’ve got a fair coin.

[The two records](lean/Distinguish.lean) · [The inverse](lean/Reversal.lean) · [The decoder](lean/Decoder.lean)

## Theorem 2

I set the pair gate once for $n$ walkers. Keep any $k$ of the labels with $2\leq k<n$ and trace out the rest. For every fixed finite distance $D$, the probability of finding the survivors within diameter $D$ tends to zero. On the ring I take the limit in circumference first, then the limit in time. On the line the intact packet can start at a single site.

[Brunnian states of arbitrary order](lean/Brunnian.lean) · [The pair gate](lean/PairLocal.lean) · [The return](lean/Rigidity.lean)

## Reproduce

Run `make lean` with Lean 4.35.0 and Python 3.10 or later. Run `make verify` to check the public axiom reports and the integer data for the plate. Build the paper with `make paper` using XeLaTeX, Latin Modern and Noto Sans Symbols. Run `make plate` with Blender 4.3.2 to rebuild the 3840 × 2160 plate.

[Verification](VERIFICATION.md) · [Audit](evidence/lean_axioms.txt) · [Plate data](visual/evidence.json)
