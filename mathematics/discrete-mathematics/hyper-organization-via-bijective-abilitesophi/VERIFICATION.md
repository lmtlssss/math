# Verification

[Lean 4.35.0](lean/lean-toolchain) · [77 modules](evidence/declarations.txt) · [883 declarations](lean/Audit.lean) · [Axioms](evidence/lean_axioms.txt) · [Build](evidence/build.txt)

~~~bash
make verify
make lean
~~~

| § | Lean |
| --- | --- |
| 2 | [`Records.two_walls`](lean/Records.lean) · [`Records.setting`](lean/Records.lean) · [`Records.restores`](lean/Records.lean) |
| 3 | [`Projection.one_wire`](lean/Projection.lean) · [`Projection.invariant`](lean/Projection.lean) · [`Projection.mean_integral`](lean/Area.lean) · [`Projection.ranks_outward`](lean/Projection.lean) · [`Projection.mean_increases`](lean/Projection.lean) · [`Crossing.crossing`](lean/Crossing.lean) |
| 4 | [`Projection.balanced`](lean/Projection.lean) · [`Projection.profile_transport`](lean/Projection.lean) · [`Projection.threshold_transport`](lean/Projection.lean) · [`Projection.mean_transport`](lean/Projection.lean) |
| 5 | [`Profile.step`](lean/Profile.lean) · [`Profile.exact_depth`](lean/Profile.lean) · [`Profile.line_limit`](lean/Profile.lean) · [`Profile.line_attainment`](lean/Profile.lean) |
| 6 | [`Rigidity.exact_rigidity`](lean/Rigidity.lean) · [`Rigidity.mean_iff`](lean/Rigidity.lean) · [`Rigidity.deficit_cap`](lean/Rigidity.lean) · [`Rigidity.jump`](lean/Rigidity.lean) · [`Imperfect.imperfect`](lean/Imperfect.lean) |
| 7 | [`Projection.watanabe`](lean/Area.lean) · [`Imperfect.noisy_marks`](lean/Imperfect.lean) · [`Noise.distinction`](lean/Noise.lean) · [`Rigidity.noisy_deficit`](lean/Rigidity.lean) |
| 8 | [`Records.round_trip`](lean/Records.lean) · [`Records.ten_double`](lean/Records.lean) · [`Records.ten_line`](lean/Records.lean) · [`Records.receipt`](lean/Records.lean) · [`Records.clock`](lean/Records.lean) |
| 9 | [`Circulation.image`](lean/Circulation.lean) · [`Circulation.kernel`](lean/Circulation.lean) · [`Circulation.cut_balance`](lean/Circulation.lean) · [`Circulation.finite_depth`](lean/Circulation.lean) · [`Circulation.recorded_inverse`](lean/Circulation.lean) |
| 10 | [`Plain.shannon`](lean/JointPrice.lean) · [`Scale.threshold`](lean/Scale.lean) |
| 11 | [`Harmonic.entropy_series`](lean/LogSeries.lean) · [`Harmonic.uniform_error`](lean/LogSeries.lean) |
| 12 | [`Conversion.transduce`](lean/Conversion.lean) · [`Plain.paid`](lean/Switch.lean) · [`Plain.transfer_success`](lean/Switch.lean) |
| 13 | [`Radial.entropy_witness`](lean/Radial.lean) · [`Radial.setup_witness`](lean/Radial.lean) |
| 14 | [`Witness.entropy_norm`](lean/Witness.lean) · [`Assembly.entropy_family`](lean/Joint.lean) · [`Assembly.setup_family`](lean/Joint.lean) · [`Relative.entropy`](lean/FromLabels.lean) · [`Relative.setup`](lean/FromLabels.lean) |
| 15 | [`Relative.integrate`](lean/Cone.lean) · [`Relative.full_gram`](lean/Average.lean) · [`Relative.lip_linear`](lean/NetLip.lean) · [`Relative.dominates_mean`](lean/Born.lean) · [`Relative.estimate`](lean/Born.lean) · [`Pack.compile`](lean/Implement.lean) · [`Plain.upper`](lean/JointPrice.lean) |
| 16 | [`Frequencies.pair_count`](lean/Frequencies.lean) · [`Frequencies.all_integers`](lean/Frequencies.lean) · [`Frequencies.all_bands`](lean/Frequencies.lean) · [`Frequencies.two_moments`](lean/Frequencies.lean) · [`Frequencies.real_agreement`](lean/Frequencies.lean) |
| 17 | [`Fejer.strong`](lean/Fejer.lean) · [`Fejer.separated`](lean/Fejer.lean) · [`Fejer.variance_budget`](lean/FejerRate.lean) · [`Fejer.large_gap`](lean/FejerRate.lean) |
| 18 | [`FejerSign.signed_gap`](lean/FejerSign.lean) · [`Dilution.weighted_error`](lean/Dilution.lean) · [`Signed.query_lower`](lean/CircuitSigned.lean) · [`Fejer.query_scale`](lean/FejerRate.lean) |
| 19 | [`Heavy.separation`](lean/Heavy.lean) · [`Plain.lower`](lean/JointPrice.lean) · [`Plain.separation`](lean/Comparison.lean) · [`Bias.accounting`](lean/Bias.lean) · [`Acceptance.success`](lean/Acceptance.lean) · [`BitCalls.experiment`](lean/BitCalls.lean) · [`BitCalls.composition`](lean/Composition.lean) |
| 20 | [`Records.letters`](lean/Correspondence.lean) · [`Records.inventory`](lean/Correspondence.lean) · [`Records.catalogues`](lean/Correspondence.lean) · [`Records.shuffled`](lean/Records.lean) |

## The experiment

The first failure to look for is a pair of different words arriving at one address. A gate could also use a wire twice, omit the last wire when the width is odd, change the mass of a marginal, or report a relation on a uniform preparation. The verifier checks the permutation and the inverse on every word and counts even the cells of weight zero.

`python3 verification/verify.py --check` compares the run with `verification/receipt.json`. Widths 1 through 10 give 160 snapshots, 52,140 word and inverse checks, 156,420 weighted marginals and 7,114,572 cell comparisons. The first wire has weights (1,0), (3,1) or (1,1). For the uniform control every deficit vanishes.

`python3 visual/build_scene.py` checks the coordinates of the two tetrahedra and the counts on their projections. The same file builds the plate in Blender.
