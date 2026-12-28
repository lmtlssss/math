# Bibliography / DOI audit — 2026-12-23

Independent audit for issue #2, checked 2026-12-23 against the Zenodo API
(`https://zenodo.org/api/records/<id>`) and DataCite
(`https://api.datacite.org/dois/<doi>`). Repository HEAD audited:
`cf8116713ea8cab96d95470025c42acf396736c0`.

Method: every `10.5281/zenodo.*` identifier in the tree was extracted
(41 unique record IDs, 241 occurrences), each resolved at both registries
(all 41 returned HTTP 200 at both), and grouped by Zenodo `conceptrecid`
into 22 works. The 40 unique non-Zenodo DOIs cited as prior art were also
resolved (Crossref/DataCite/doi.org handle API; all 40 resolve).
Machine-readable version: `bibliography-audit-2026-12-23.tsv` (one row per
work). Consistency check: `check_bibliography.py`.

## The three flagged records, resolved

- **Affine Cycles** — not a conflict. `10.5281/zenodo.23931722` is v1.0.0
  (2026-11-03) and `10.5281/zenodo.24618347` is v1.1.0 (2026-11-28), same
  concept DOI `10.5281/zenodo.23931721`. README/CITATION cite v1.1.0;
  `metadata.json`/`MANIFEST.json` say version 1.1.0 but carry the v1.0.0
  DOI — that pairing is the one real defect (see below).
- **Robust Amplitude Elimination** — same shape. `10.5281/zenodo.23897131`
  is v1.0.0 (2026-11-02), `10.5281/zenodo.24618350` is v1.1.0 (2026-11-28),
  concept `10.5281/zenodo.23897130`. Same metadata/MANIFEST version-vs-DOI
  mismatch.
- **Aquarius** — confirmed. `10.5281/zenodo.24756098` is v1.8.0
  (2026-12-02) under concept DOI `10.5281/zenodo.24620018`;
  `10.5281/zenodo.25464866` is v2.2.2 (2026-12-20) under the same concept.
  The root README labels concept vs version correctly.

## Concept vs version DOI

Three identifiers in the tree are concept DOIs, and each is labelled as
such where used: Aquarius `24620018`, Spectral Twins `24724860`,
hyper-organization `25530703`. Note the Zenodo API returns the latest
version's metadata for a concept record ID, so a concept DOI must never be
quoted with a version number. All other identifiers are version DOIs.
Most works' concept DOI does not appear in the tree at all (only version
DOIs); the TSV records it for each work.

## Optional corrections (authoritative proof in hand, not applied here)

These files state version 1.1.0 beside the v1.0.0 DOI. If the version field
governs, the DOI/record ID should be the v1.1.0 record; if the archived
v1.0.0 files govern, the version field should read 1.0.0. Maintainer's call:

- `mathematics/analysis/affine-cycles/metadata.json:18,20` and
  `MANIFEST.json:4`: `23931722` (v1.0.0) vs stated version 1.1.0
  (`24618347`).
- `mathematics/analysis/homogeneous-amplitude-elimination/metadata.json:17,19`
  and `MANIFEST.json:4`: `23897131` (v1.0.0) vs stated version 1.1.0
  (`24618350`).

Paper sources and workflow files citing the v1.0.0 DOIs are historically
correct for the v1.0.0 release and need no change.

## Caveats / unresolved

- Which archived file set byte-matches the current tree was not verified;
  this audit establishes identifier/version relationships, not file identity.
- Winding and Mirrored appears only as v1.1.0 (`24618375`, concept
  `24417766`); no v1.0.0 record is cited in the tree.
- No DOI in the tree failed to resolve; nothing is claimed nonexistent.

## Works inventory (22)

| Work | Concept DOI | Version DOIs in repo |
|---|---|---|
| Exact Nonnegative Rank of a Twelve-State Composition Tensor | `10.5281/zenodo.23678772` | v1.0.0=10.5281/zenodo.23678773 (2026-10-27) |
| A Three-Bit Boundary for Cyclic Boolean–Modular Inversion | `10.5281/zenodo.23680528` | v1.0.0=10.5281/zenodo.23680529 (2026-10-27); v1.1.0=10.5281/zenodo.24618370 (2026-11-28) |
| Twenty Signed Products for a Twelve-State Composition Tensor | `10.5281/zenodo.23695065` | v1.0.0=10.5281/zenodo.23695066 (2026-10-27); v1.1.0=10.5281/zenodo.24618344 (2026-11-28) |
| Exact Counting for a Boolean–Modular Equation with Bounded Tap Span | `10.5281/zenodo.23697062` | v1.0.0=10.5281/zenodo.23697063 (2026-10-27); v1.1.0=10.5281/zenodo.24618362 (2026-11-28) |
| Affine Fibers and a Fibonacci Bound for Boolean–Modular Inversion | `10.5281/zenodo.23697725` | v1.0.0=10.5281/zenodo.23697726 (2026-10-27); v1.1.0=10.5281/zenodo.24618357 (2026-11-28) |
| Exact State Complexity of Two-Stage Addition | `10.5281/zenodo.23698616` | v1.0.0=10.5281/zenodo.23698617 (2026-10-27); v1.1.0=10.5281/zenodo.24618293 (2026-11-28) |
| Exact Counts of Sum-and-Carry Functions for Cascaded Addition | `10.5281/zenodo.23700192` | v1.0.0=10.5281/zenodo.23700193 (2026-10-27); v1.1.0=10.5281/zenodo.24618367 (2026-11-28) |
| Two Sparse Binary Operators with Optimal Generating Length | `10.5281/zenodo.23701586` | v1.0.0=10.5281/zenodo.23701587 (2026-10-27); v1.1.0=10.5281/zenodo.24618340 (2026-11-28) |
| Ordered Carry Frontiers for Parallel Addition | `10.5281/zenodo.23702846` | v1.0.0=10.5281/zenodo.23702847 (2026-10-27); v1.1.0=10.5281/zenodo.24618369 (2026-11-28) |
| Cyclic-Shift Energies: Minimal State and Cyclotomic Gaps | `10.5281/zenodo.23897126` | v1.0.0=10.5281/zenodo.23897127 (2026-11-02) |
| Robust Amplitude Elimination and Exact Lattice-Phase Selection | `10.5281/zenodo.23897130` | v1.0.0=10.5281/zenodo.23897131 (2026-11-02); v1.1.0=10.5281/zenodo.24618350 (2026-11-28) |
| Sharp Observation Bounds and Minimal Peak Horizons for Damped Recurrences | `10.5281/zenodo.23897132` | v1.0.0=10.5281/zenodo.23897133 (2026-11-02); v1.0.1=10.5281/zenodo.23900237 (2026-11-02) |
| Affine Cycles: Exact Cut Defects and Minimal Retained State | `10.5281/zenodo.23931721` | v1.0.0=10.5281/zenodo.23931722 (2026-11-03); v1.1.0=10.5281/zenodo.24618347 (2026-11-28) |
| ᑕ. (TAA): Exact State Contraction — Definition, Trace Preservation, and Affine-Cost Composition | `10.5281/zenodo.24054437` | v1.0.0=10.5281/zenodo.24054438 (2026-11-08); v1.1.0=10.5281/zenodo.24618368 (2026-11-28) |
| The Unifier: Exact State Contraction on the Hydrostatic Inertia Plane | `10.5281/zenodo.24415210` | v1.0.0=10.5281/zenodo.24415211 (2026-11-21); v1.1.0=10.5281/zenodo.24618372 (2026-11-28) |
| Winding and Mirrored: Exact Two-Sheet Geometry on the Hilbert Ring | `10.5281/zenodo.24417766` | v1.1.0=10.5281/zenodo.24618375 (2026-11-28) |
| Aquarius: Exact Reading and Writing in a Closed Circulation | `10.5281/zenodo.24620018` | v2.2.2=10.5281/zenodo.24620018 (2026-12-20); v1.8.0=10.5281/zenodo.24756098 (2026-12-02); v2.2.2=10.5281/zenodo.25464866 (2026-12-20) |
| Observation-Relative Contraction and Constructive Frontier Solving for Spectral Exact-One Twins | `10.5281/zenodo.24724860` | v1.1.1=10.5281/zenodo.24724860 (2026-12-01); v1.0.0=10.5281/zenodo.24724861 (2026-12-01); v1.1.0=10.5281/zenodo.24727656 (2026-12-01); v1.1.1=10.5281/zenodo.24728012 (2026-12-01) |
| Ars Hermetica Computandi: A Mathematical Construction of Recursive Computational Geometry, Logical Time, and Empirical Metamathematics | `10.5281/zenodo.25093971` | v1.0=10.5281/zenodo.25093972 (2026-12-11) |
| Principia Computandi Monadica: Recursive Computational Closure, Bidirectional Logical Evolution, and the Structured Transmission of Da'at | `10.5281/zenodo.25093973` | v1.0=10.5281/zenodo.25093974 (2026-12-11) |
| Generating Functions and Softspace: Algebraic Representations of Computation, Reversible State Reduction, and Recursive Compilation | `10.5281/zenodo.25093979` | v1.0=10.5281/zenodo.25093980 (2026-12-11) |
| hyper-organization via bijective abilitesophi | `10.5281/zenodo.25530703` | v1.2.0=10.5281/zenodo.25530703 (2026-12-22); v1.2.0=10.5281/zenodo.25540219 (2026-12-22) |
