# Verification

[Lean 4.35.0](lean/lean-toolchain) · [23 modules](lean/lakefile.toml) · [415 public declarations](lean/Audit.lean) · [Axiom reports](evidence/lean_axioms.txt)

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

## Rebuild and audit

Run `make lean` from the paper directory. Lake resolves the pinned mathlib revision and builds the modules. The audit walks every compiled declaration belonging to the 23 source modules, including private declarations and compiler output. It compares the inventory with the public manifest and checks every dependency report. The permitted foundational axioms are `propext`, `Classical.choice` and `Quot.sound`. The recorded run checked 705 declarations, including 290 internal or private names. The two recursive functions also have compiler-generated execution companions. The audit checks that their parent definitions are safe and includes their dependencies.

The reference output is in [build.txt](evidence/build.txt). The diagram uses eight three-bit words. The five stored heights for each word are the input, two successive XORs and the two inverse operations. The continuous curves between the stations are drawing guides.
