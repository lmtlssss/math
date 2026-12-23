# Independent verification receipt — 22 December 2026

Independent clean-build check of the Lean proof of Theorem 4
(Shannon entropy estimation, `Plain.shannon` in `lean/JointPrice.lean`),
run by a stranger to the project, following the repository as published.

## Verdict

**PASS, with caveats listed below.** The proof builds clean on the pinned
toolchain and the theorem depends only on Lean's three standard axioms.
This verifies that the formal proof compiles as written. It does not by
itself verify that the formal statement matches every English or physical
claim made about it.

## Source pinned

- Repository: `lmtlssss/math`
- Commit: `cf8116713ea8cab96d95470025c42acf396736c0`
- Paper: *hyper-organization via bijective abilitesophi*, version 1.2.0,
  DOI `10.5281/zenodo.25540219`
- File: `mathematics/discrete-mathematics/hyper-organization-via-bijective-abilitesophi/lean/JointPrice.lean`
- `JointPrice.lean` SHA-256:
  `c5327852d402e92277c0d2ee9681e245c948cc9e9f2e3844241f6b4d51a63650`
- Toolchain: `leanprover/lean4:v4.35.0`
  (Lean 4.35.0, commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`)

## What was run

Two independent build lanes, same result.

Lane 1 (sandboxed, x86_64 Linux, no network or credentials during build):

- `lake build JointPrice` from a clean tree: **exit 0**, 3,166 jobs.
- Full default `lake build`: **exit 0**, 3,196 jobs, 77 project oleans.
- `#print axioms Abilitesophi.Plain.shannon`:
  `[propext, Classical.choice, Quot.sound]` — standard axioms only,
  no `sorryAx`, no custom axiom. `Plain.lower`, `Plain.upper`, and
  `Plain.tight` the same.
- Source scan: no `sorry` / `admit` / custom `axiom` / `native_decide` /
  `unsafe` in the project Lean sources.
- Mathlib dependency oleans came from Mathlib's public cache
  (`lake exe cache get`, the standard workflow); project modules were
  built clean from source. Mathlib itself was not rebuilt from source.
- Build warnings only (Mathlib module-system import notices); no errors.

Lane 2 (separate isolated environment):

- Lean 4.35.0 build: 0 errors; audit file exit 0; 883 declarations
  checked, 0 `sorryAx`; source scan clean.
- `Plain.shannon` and 11 related declarations: standard axioms only.

## Caveats, stated plainly

1. **Version/link mismatch in the announcement post.** The 22 December
   2026 post announcing the proof links version 1.0.0
   (DOI `10.5281/zenodo.25530704`), which contains no query-complexity
   theorem. The theorem is in version 1.2.0
   (DOI `10.5281/zenodo.25540219`). Anyone following the post link lands
   on a version without the claimed result. Suggest updating the link.
2. **Zenodo archive bytes not compared.** This check ran against the
   GitHub source at the commit above; the DOI archive was not
   byte-compared against it.
3. **"Tight" is Theta only.** The bounds are
   `(sqrt(N/epsilon) + (ln N)/epsilon) / 2^119 <= Q <=
   240,000,004 * (sqrt(N/epsilon) + (ln N)/epsilon)`.
   The constants span roughly 1.6e44. At fixed epsilon this is
   Theta(sqrt N); it is not a practical query count.
4. **Model limits.** N >= 2 labels, 0 < epsilon <= 1/32 bits, success
   probability >= 2/3, purified access (one query applies the
   purification unitary or its inverse). Purified access is stronger
   than probability-oracle access; the bound should not be compared
   directly with probability-oracle bounds.
5. **Formal vs. English.** Compilation proves validity inside the
   formalized purified-unitary model. Whether the definitions faithfully
   capture the paper's prose, and any physical-hardware claim, needs
   domain-expert review. No `lean4checker` replay was run.
6. **Novelty not settled by this check.** Fixed-precision Theta(sqrt N)
   is known territory; the joint epsilon-dependence in the purified
   model, and the claimed contradiction with prior work, turn on
   oracle-model equivalence, which a clean build does not settle.

## Reproduce

```bash
git clone https://github.com/lmtlssss/math
cd math
git checkout cf8116713ea8cab96d95470025c42acf396736c0
cd mathematics/discrete-mathematics/hyper-organization-via-bijective-abilitesophi/lean
lake exe cache get   # Mathlib cache, standard workflow
lake build JointPrice
cat > /tmp/AxiomCheck.lean <<'EOF'
import JointPrice
#print axioms Abilitesophi.Plain.shannon
EOF
lake env lean /tmp/AxiomCheck.lean
# expected: 'Abilitesophi.Plain.shannon' depends on axioms:
# [propext, Classical.choice, Quot.sound]
```
