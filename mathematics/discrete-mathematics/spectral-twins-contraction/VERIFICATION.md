# Verification contract

The mathematical proofs in `paper.tex` and the Lean 4.35.0 development in `lean/` cover all eight theorems (`S1`–`S8`) with `25` axiom-audited declarations on the standard axioms alone (`propext`, `Classical.choice`, `Quot.sound`) and zero `sorry`. The standalone exact-arithmetic Python verifier `verify.py` supplements both with independent exact replays.

Failure modes guarded:

- computing Gram eigenvalues in floating point instead of exact rational-canonical integer similarity `B_i P_i = P_i J` with two-sided scalar inverses `P_i P_i^\dagger = d I_9`;
- asserting integer Smith normal form from determinants without verifying explicit unimodular multipliers `L_i L_i^{-1} = I_9` and `R_i R_i^{-1} = I_9` over `Z`;
- omitting carry-overflow pruning (`t >= 2`) or confusing unbounded integer partial sums with the exact `tritCap` quotient state in `{0, 1, 2}`;
- testing a solver on a single canonical variable or clause order instead of verifying strict invariance under random `(sigma, tau)` permutations in `S_9 × S_9`;
- conflating the insufficiency of a fixed invariant summary with the decidability of the underlying constraint family.

`verify.py` replays exact cubic regularity, four-step walk connectivity, exact Faddeev–LeVerrier Gram characteristic polynomials, exact ranks and maximal unit minors, balanced-ternary integer witnesses, `F_3` solution counts, uniqueness of the six-clause UNSAT core `{2, 3, 4, 6, 7, 8}` of `PST-009-U`, exact brute-force vs. Trit-Ceiling Frontier Automaton counts across both natural and minimum-cut variable orders on all four instances (`PST-009-U`, `PST-009-S`, `HNC-009-U`, `HNC-009-M`), and `2,000` randomized clause-and-variable permutations (`500` per instance). Receipts live in `evidence/lean_axioms.txt` and `evidence/verify_receipt.txt`.
