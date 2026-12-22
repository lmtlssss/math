# Robust Amplitude Elimination and Exact Lattice-Phase Selection

**🜘lmtlssss🜐 · 28 November 2026 · Version 1.1.0**
DOI: [10.5281/zenodo.24618350](https://doi.org/10.5281/zenodo.24618350)

For a finite family of designs, a translating common lattice reduces the choice under all scenario constraints to residue cells and affine envelopes. It gives rational selection probabilities, expected optima and boundary decisions. A four-design example separates the continuous winner from the phase-selection probabilities. A second theorem proves persistent reversal under arbitrarily fine lattice refinement.

## Principal contribution

Move the lattice once and the same shift applies to every design. The common phase determines which designs are available and which of them wins. The phase-selection law gives the exact probability of each choice and the expected optimum. The refinement theorem shows how the winner can reverse at arbitrarily fine spacing. The proofs build on scalar monotonicity, interval elimination, homogeneity and line-envelope geometry.

## Full-resolution mathematical figure

![Robust Amplitude Elimination and Exact Lattice-Phase Selection](figures/00-cover-4k.png)

[Download original 3840 × 2705 PNG](figures/00-cover-4k.png) · [Zenodo archival PNG](https://zenodo.org/api/records/23897131/files/00-cover.png/content) · [GitHub release assets](https://github.com/lmtlssss/math/releases/tag/homogeneous-amplitude-elimination-v1.0.0)


## Files

`paper.tex` is the mathematical manuscript. `verify.py` reconstructs the foundational examples; `verify_extension.py` reconstructs the principal discovery and its independent comparisons. `evidence/verification.json` and `evidence/discovery.json` contain the observed results; `evidence/figure.json` is the figure certificate. `visual/build_scene.py` and `visual/scene_common.py` construct the native mathematical diagram from that certificate.

The release includes `paper.pdf`, `00-cover.png` at native 3840-pixel width, `homogeneous-amplitude-elimination.blend`, and `source-and-proof.zip`. The saved scene and image embed the publication DOI. The figure follows the author's established mathematical visual series.

## Reproduce

Run `python3 verify.py --output evidence/verification.json`, then `python3 verify_extension.py`, from this directory. The second command writes the current figure certificate. Use Python 3.11 or later and the dependencies in `requirements.txt`. The verifier checks 2400 grid instances, including 1533 feasible cases. It propagates the state independently for 200 scaling steps and checks the design reversal and empty-grid interval exactly.

The second program checks the four-design phase diagram against independent choices of origin and 400 direct grid enumerations. It checks 425 strict reversals under refinement, exact boundary ties and one-sided feasibility events.

Typeset with `xelatex -interaction=nonstopmode -halt-on-error paper.tex` twice. The manuscript uses Latin Modern and Noto Sans Symbols, following earlier notes in the series. The release PDF was also built natively with `tectonic --keep-logs paper.tex` (Tectonic 0.17.0).

For the native figure, open the original public tensor-series style scene as the input file and run this paper's builder:

```sh
FIGURE_OUTPUT="$PWD/release" MATHEMATICS_FONT=/path/to/DejaVuSans.ttf \
  blender --background /path/to/twelve-state-tensor-rank35.blend \
  --python visual/build_scene.py
```

The style authority is the author's [tensor-note-v1.0.0 release](https://github.com/lmtlssss/math/releases/tag/tensor-note-v1.0.0). The builder preserves the source scene file, reuses its world and render/color settings, and records its SHA-256 in `render-receipt.json`. Text is converted to mesh geometry. The published package contains no font files.

## Citation and licence

Use `CITATION.cff` or `CITATION.bib`. Mathematical text, data and figure specification are CC BY 4.0. Code is MIT licensed. See `LICENSE.md`.
