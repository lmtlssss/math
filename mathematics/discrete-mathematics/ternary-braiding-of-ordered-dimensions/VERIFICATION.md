# Verification

[Lean 4.35.0](lean/lean-toolchain) · [61 modules](lean/lakefile.toml) · [901 public declarations](lean/Audit.lean) · [Axiom reports](evidence/lean_axioms.txt)

## The statements

The carrier in Theorem 1 can be any label. The observed classical data consist of the complete direction record. A second test gives the observer every matrix entry of an arbitrary proper subsystem. The two preparations agree in both tests. After the Walsh transformation and reversible XORs, observing the carrier returns the sign exactly.

Theorem 2 fixes the intended order before tracing out the complementary set. All smaller groups use the original pair gate. The formal distance cutoff is a natural number, since distances on both lattices are integral. The ring probability is defined at positive circumference. Extending this sequence by zero at index zero leaves its limit unchanged.

| Argument | Lean source | Main declaration |
|---|---|---|
| Observations on any set of labels | [Distinguish](lean/Distinguish.lean) | `distinguish_set` |
| Conditioning on the actual outcome and undoing the braid | [Reversal](lean/Reversal.lean) | `nondemolition`, `reread` |
| Gate on a chosen pair with all other labels fixed | [PairLocal](lean/PairLocal.lean) | `pair_local` |
| Any order of all coincident pairs | [PairGate](lean/PairGate.lean) | `pairwise_coin` |
| Walsh phases and short groups | [Phase](lean/Phase.lean), [Coin](lean/Coin.lean) | `phase_pairs`, `coin_rigid`, `coin_pair_iff` |
| The full contact return | [Density](lean/Density.lean), [Decoder](lean/Decoder.lean) | `coin_exponential`, `coin_decoder` |
| The 32 modes and reversible XORs | [Bridge](lean/Bridge.lean) | `pulsar_lift`, `abilitesophi_parity` |
| The unitary evolution on square-summable vectors | [UnitWalk](lean/UnitWalk.lean) | `UnitaryWalk.iter`, `UnitaryWalk.amplitudes` |
| Partial trace on original labels | [Labels](lean/Labels.lean), [Trace](lean/Trace.lean) | `lostSlice_original`, `lost_measure` |
| Read all translations at one coordinate | [Coherent](lean/Coherent.lean) | `Law.readout`, `Window.total` |
| Outgoing mass through a fixed gap | [Flux](lean/Flux.lean) | `Flow.flux` |
| No persistent limiting orbit | [Rigidity](lean/Rigidity.lean) | `Orbit.zero` |
| Decay on the line | [Dispersion](lean/Dispersion.lean) | `Law.suborbit`, `Law.escape`, `line_loss` |
| Ring and line comparison | [RingWalk](lean/RingWalk.lean), [RingLoss](lean/RingLoss.lean) | `ring_line`, `ringLoss_eq` |
| Localized packets | [Packet](lean/Packet.lean), [PairGate](lean/PairGate.lean) | `packet_density`, `packet_loss`, `packetCertain` |
| The order and the surviving subset | [Brunnian](lean/Brunnian.lean) | `brunnian`, `localized`, `arbitrary_order` |

## Where the proofs meet

Give me a register length and a wire. The circuit selects the branch on that wire. The walk selects one of two orthogonal subspaces. The theorem compares their unnormalized vectors after the inverse, so the rejected branch has to be exactly zero. The time is chosen before the mark, the length, the wire, the answer and the input sign.

| Argument | Source | Declaration in Thread |
|---|---|---|
| Ordered wire addresses on a nested qbit register | [QbitState](lean/QbitState.lean), [QbitRead](lean/QbitRead.lean) | `Qbit.open_pack`, `Qbit.pack_open`, `Qbit.reverse`, `Qbit.restore` |
| Difference between the intact and cut walks | [Interaction](lean/Interaction.lean), [ThreeTails](lean/ThreeTails.lean) | `Tails.clique_threshold` |
| Infinite sites and self-adjoint generator | [Rays](lean/Rays.lean), [RaysAdjoint](lean/RaysAdjoint.lean), [RaysColumns](lean/RaysColumns.lean) | `Rays.selfAdjoint_H`, `Rays.H_e`, `Rays.H_a`, `Rays.H_tail` |
| Norm bound at the three cut edges | [RaysJunction](lean/RaysJunction.lean) | `Rays.junction` |
| Exponential flow, change of mark and sign sectors | [Agreement](lean/Agreement.lean), [Launch](lean/Launch.lean) | `Tails.agreement`, `Launch.send` |
| Theorems 1 and 3 on the same register | [UniversalRead](lean/UniversalRead.lean), [ThreadTheorem](lean/ThreadTheorem.lean) | `Rays.three_entrances`, `Rays.exact_readout` |
| Clock error and nominal setting | [Nominal](lean/Nominal.lean) | `Rays.exact_error`, `Rays.nominal` |
| Equal entrances in the reduced equations | [TwoHeads](lean/TwoHeads.lean) | `Entrances.double_iff`, `Entrances.crossing` |
| Search with independent exterior directions | [SourceLaw](lean/SourceLaw.lean), [UnboundedSource](lean/UnboundedSource.lean) | `Exposure.one_per_vertex`, `Exposure.unbounded_source` |
| Construct the two-mode system and estimate its residuals | [Compression](lean/Compression.lean), [LoadBasis](lean/LoadBasis.lean), [LoadErrors](lean/LoadErrors.lean) | `Load.eigenbasis`, `Load.rates` |
| Uniform error on compact intervals and bound at all times | [ModeGap](lean/ModeGap.lean), [LoadTransfer](lean/LoadTransfer.lean), [LoadBlock](lean/LoadBlock.lean) | `Load.Pair.upper`, `Load.Pair.fixed`, `Load.block_limits` |
| Theorem 4, including the two load examples | [Independent](lean/Independent.lean) | `Load.independent`, `Load.independent_critical`, `Load.independent_balanced` |
| Changing only the marked potential | [MarkedShift](lean/MarkedShift.lean), [Retune](lean/Retune.lean) | `Exposure.compensation`, `Exposure.retuned_limit` |
| Marked-only load, all times | [StrongLoad](lean/StrongLoad.lean) | `Load.strong_start` |
| Common driver and arbitrary mark | [SearchCost](lean/SearchCost.lean) | `SearchCost.lower_bound` |

## What the statements take as input

Theorem 3 takes only the size bound on the complete graph. The space is the direct sum of the two invariant sign sectors and three copies of the square-summable sequences. Only the span of the two promised inputs is needed. The map in Launch takes their two coefficients. It agrees with the full launch on that span. The full eight-word numerical calculation gives a separate check of that reduction. The test needs coherent coupling of the two complete words, a phase change at the entrances, the inverse walk and a measurement with two outcomes. The classical data in the title are the ordered directions in §3.

For three entrances the proof constructs all operators. The general entrance-count comparison in §12 takes the reduced equations and the two derivative estimates as input. For an unbounded exterior in §13 I start with a unitary adjoint flow and use the two stated derivatives on the starting vectors.

Theorem 4 takes a complete-graph block, a self-adjoint combined generator, pairwise orthogonal exterior columns and the load and exterior limits in §13. It derives the error bounds. The marked-only estimates in §14 take the displayed Hamiltonian columns as input. The retuned limit uses a bound on the exterior action on the attached vector. The search cost proof uses a common bounded self-adjoint driver. These are mathematical conditions, distinct from the kernel's axiom inventory.

## Rebuild and audit

Run `make lean` with the pinned toolchain. Run `make glean` with glean 0.7.0 on the executable path and the dependencies prepared. The [build script](lean/glean.sh) accepts an absolute path to the executable. It builds in a fresh directory and asks Lean 4.35.0 to read the resulting objects. The reference build used the two executables directly with prebuilt dependencies on arm64 macOS.

The audit visits 1,552 declarations, including 651 internal or private names, in all 61 proof modules. It checks the safe parents of the compiler's recursive execution companions. It checks each dependency set against `propext`, `Classical.choice` and `Quot.sound`. It regenerates the public inventory in memory, requires an exact match with Audit.lean, and reads all 901 public axiom reports. See [build output](evidence/build.txt), [Lean output](evidence/theorems.txt), [source statements](evidence/statements.txt) and [reports](evidence/lean_axioms.txt).

The offline command `make verify` checks the recorded reports, entry points and eight plate paths. The command `make experiment` runs the native qbit and numerical replays.
