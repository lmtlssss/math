# hyper-organization via bijective abilitesophi

**🜘lmtlssss🜐 · 22 December 2026 · Version 1.0.1**

[Read at aquarius♒︎lab](https://research.aquariuslab.org/hyper-organization-via-bijective-abilitesophi/) · [Paper](https://zenodo.org/api/records/25532990/files/paper.pdf/content) · [DOI](https://doi.org/10.5281/zenodo.25532990) · [Release](https://github.com/lmtlssss/math/releases/tag/hyper-organization-via-bijective-abilitesophi-v1.0.1)

If you gave me all three shadows of the lights in either of these cubes I could draw you the same square three times. Tell me which point on one wall went with which point on the other and I can tell you which cube you gave me.

[![The four even and four odd vertices of a cube project onto the same square.](figures/00-cover-4k.png)](figures/00-cover-4k.png)

## The experiment

Fix one wire. Prepare the other wires independently with fair coins. Take the parity of each marked wire and its fresh neighbour, keep the neighbour and mark both. The joint entropy of the machine stays fixed. The number of wires you need to read together to recover the setting grows at every layer.

At ten wires the two arrangements reach the far end in four layers and nine layers respectively. Reversing either circuit brings the setting back to one wire.

## Reproduce

Run `make verify` with Python 3.10 or later and `make lean` with Lean 4.35.0. Build the paper with `make paper` using XeLaTeX, Latin Modern and Noto Sans Symbols. Run `make plate` with Blender 5.3.1 to rebuild the separate plate.

The manuscript gives the information bounds. The Lean files prove the transfer rule, the count on every partial observation and the converse from the edge sums. The Python run checks the cell weights against the formula throughout both journeys.
