# Verification

The first failure to look for is a pair of different words arriving at one address. A gate could also use a wire twice, omit the last wire when the width is odd, change the mass of a marginal, or report a relation on a uniform preparation. The verifier checks the permutation and the inverse on every word and counts even the cells of weight zero.

`python3 verification/verify.py --check` compares the run with `verification/receipt.json`. Widths 1 through 10 give 160 snapshots, 52,140 word and inverse checks, 156,420 weighted marginals and 7,114,572 cell comparisons. The first wire has weights (1,0), (3,1) or (1,1). For the uniform control every deficit vanishes.

`cd lean && lake build && lake env lean Audit.lean` checks 16 theorems and prints their axiom dependencies. The audit uses Lean 4.35.0 and reports only `propext` and `Quot.sound`. The manuscript supplies the entropy, depth and stability proofs.

`python3 visual/build_scene.py` checks the coordinates of the two tetrahedra and the counts on their projections. The same file builds the plate in Blender.
