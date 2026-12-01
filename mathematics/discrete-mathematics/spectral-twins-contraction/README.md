# Observation-Relative Contraction and Constructive Frontier Solving for Spectral Exact-One Twins

**🜘lmtlssss🜐 · 1 December 2026 · Version 1.1.1**

Mathematics / Discrete mathematics

[Paper](https://github.com/colony-technology/math/releases/download/spectral-twins-contraction-v1.1.1/paper.pdf) · [DOI](https://doi.org/10.5281/zenodo.24728012)

Rooke Alan Poole's Spectral Twin Benchmark (`PST-009-U` and `PST-009-S`) exhibits two connected strict cubic nine-variable, nine-clause positive ternary exact-one satisfiability instances whose incidence matrices share identical singular spectra, all Gram power traces, integer Smith normal form `diag(1, 1, 1, 1, 1, 1, 1, 1, 0)`, and rank eight over every field, while yielding opposite Boolean model counts `N(A_U) = 0` and `N(A_S) = 1`.

This package distinguishes and machine-checks three exact results across Theorems S1 to S8 (`25` axiom-audited Lean 4.35.0 declarations on the standard axioms alone, zero `sorry`):

- **Invariant insufficiency (Theorems S1–S2):** explicit rational-canonical Gram similarity matrices (`P_i P_i^† = 36 I_9`, `B_i P_i = P_i J_PST`), explicit integer unimodular Smith multipliers in `GL_9(Z)`, a direct unimodular bridge `(L_S^-1 L_U) A_U (R_U R_S^-1) = A_S`, opposite Boolean model counts `0` and `1`, the unique six-clause core `{2, 3, 4, 6, 7, 8}`, and general fiber insufficiency.
- **Structural explanation under observation-relative contraction (Theorems S3–S5):** `ᑕ._G` (*Exact State Contraction*), *The Unifier* Theorem T4, and *Aquarius* Theorem A18(c) establish why spectra and Smith normal form lose Boolean feasibility. Exact-one counting respects the discrete monomial permutation group `S_m × S_n`, whereas orthogonal and unimodular integer symmetries shear across `{0, 1}^n`. `PST-009-U` admits the exact balanced-ternary witness `x_U* = (+1, +1, 0, 0, 0, 0, +1, -1, +1)` in `{-1, 0, +1}^9` and matches `PST-009-S` over `F_3` (`3` solutions each), exiting `{0, 1}^9` solely where Clause 1 drives the carry-trit `x_1 + x_2` to ceiling `2`. Three-branch hydrostatic decomposition `3x - 1 ∈ ker(A)` derives Poole's nullity-one two-value criterion directly.
- **Constructive frontier solving beyond nullity one (Theorems S6–S8):** the permutation-invariant Trit-Ceiling Frontier Automaton (`frontierCount m n A`) contracts unbounded clause sums onto `{0, 1, 2}` with carry-rail pruning at `2` and proves `frontierCount m n A = N(A)` for every `m, n` and every nonnegative integer matrix `A` of arbitrary rank and nullity. Theorem S8 constructs a connected strict cubic `9 × 9` nullity-two cospectral and Smith-identical pair, `HNC-009-U` (`N = 0`, balanced-ternary witness `(1, 1, 0, -1, 0, 0, 1, 1, 0)`) and `HNC-009-M` (`N = 3`, three disjoint exact covers), resolved directly by `frontierCount`.

## Reproduce

```bash
python3 verify.py
cd lean && lake build SpectralTwins && lake env lean AxiomCheck.lean
```

## Figure

The native Blender scene (`figures/00-cover-4k.png`, 3840 × 2160) places `PST-009-U` (left) and `PST-009-S` (right) above their identical concentric spectral floor rings at `z = 0`. On the right, the unique Boolean witness `(0, 0, 0, 0, 0, 1, 1, 0, 1)` remains inside the slab `z ∈ [0, 1]`, lifting variables 6, 7, and 9 to `+1` (cyan). On the left, the exact balanced-ternary witness `(+1, +1, 0, 0, 0, 0, +1, -1, +1)` drives Clause 1 `(1, 2, 8)` to the carry-trit ceiling `x_1 + x_2 = 2` (gold) and sends `x_8 = -1` below the Boolean floor. `visual/build_scene.py` checks all exact integer identities into `visual/evidence.json` before rendering. The plate sits alongside the manuscript as a separate 4K artifact.

## License

- Paper, documentation, and verification notes: CC BY 4.0 (see [LICENSE.md](LICENSE.md))
- Lean 4 proofs and Python verifier: MIT (see [LICENSE.md](LICENSE.md))
