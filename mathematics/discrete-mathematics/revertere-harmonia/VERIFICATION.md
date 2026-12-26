# Verification

[Lean 4.35.0](lean/lean-toolchain) · [1 module](lean/Revertere.lean) · [274 declarations](evidence/declarations.txt) · [Axioms](evidence/lean_axioms.txt) · [Build](evidence/build.txt) · [Run](evidence/verification.txt)

~~~bash
make verify
make lean
make glean
~~~

| § | Theorem | Lean |
| --- | --- | --- |
| 2 | R0, the turn | [`run_inv`](lean/Revertere.lean) · [`inv_run`](lean/Revertere.lean) |
| 3 | R1, the way back | [`returns`](lean/Revertere.lean) · [`forth`](lean/Revertere.lean) |
| 3 | R2, from form | the hypotheses of [`returns`](lean/Revertere.lean) |
| 4 | R3, the meeting | [`adjunction`](lean/Revertere.lean) · [`retardation_is_advancement`](lean/Revertere.lean) · [`one_way_through`](lean/Revertere.lean) |
| 5 | R4, what is lent comes back | [`lent_comes_back`](lean/Revertere.lean) |
| 6 | R5, harmony | [`run_comm`](lean/Revertere.lean) · [`harmony`](lean/Revertere.lean) |
| 6 | R6, the octave | [`octave`](lean/Revertere.lean) · [`octave_back`](lean/Revertere.lean) |
| 7 | R7, the contract kept | [`braid_computes`](lean/Revertere.lean) · [`palindrome`](lean/Revertere.lean) · [`contract_kept`](lean/Revertere.lean) |
| 8 | R8, the fixed law | [`fixed_law_returns`](lean/Revertere.lean) · [`trace_kept`](lean/Revertere.lean) |
| 9 | R9, the bow | [`together`](lean/Revertere.lean) · [`the_bow`](lean/Revertere.lean) · [`bow_length`](lean/Revertere.lean) |
| 10 | R10, one | [`strung_agrees`](lean/Revertere.lean) · [`strung_read`](lean/Revertere.lean) · [`even_self_turned`](lean/Revertere.lean) · [`strung_one_word`](lean/Revertere.lean) · [`one`](lean/Revertere.lean) · [`self_turned_undoes_itself`](lean/Revertere.lean) · [`self_turned_even_is_one`](lean/Revertere.lean) · [`lawful_moved`](lean/Revertere.lean) · [`moved_keeps`](lean/Revertere.lean) |
| 10 | the figure | [`the_row`](lean/Revertere.lean) · [`figure_lawful`](lean/Revertere.lean) · [`figure_down`](lean/Revertere.lean) · [`figure_up`](lean/Revertere.lean) · [`figure_stops`](lean/Revertere.lean) · [`a_unit_is_left`](lean/Revertere.lean) |
| 11 | R11, the lyre | [`harmonia`](lean/Revertere.lean) · [`two_mirrors`](lean/Revertere.lean) · [`the_mirrors`](lean/Revertere.lean) · [`down_by_the_word`](lean/Revertere.lean) · [`the_whole`](lean/Revertere.lean) · [`only_fourth`](lean/Revertere.lean) · [`only_squares`](lean/Revertere.lean) · [`only_meeting`](lean/Revertere.lean) · [`only_unit`](lean/Revertere.lean) · [`only_sum`](lean/Revertere.lean) |
| 12 | R12, the boundary | [`liftClProgram_eval`](lean/Revertere.lean) · [`qRun_rewind`](lean/Revertere.lean) · [`classical_in_FBE`](lean/Revertere.lean) · [`quantum_in_FBE`](lean/Revertere.lean) · [`fixed_boundary_erasure_equivalence`](lean/Revertere.lean) |
| 12 | R13, the load | [`totalWork_le`](lean/Revertere.lean) · [`bipartite_cz_subtrees_distinct`](lean/Revertere.lean) · [`bipartite_cz_distinct_count`](lean/Revertere.lean) · [`bipartite_cz_orthogonal`](lean/Revertere.lean) · [`bv_single_query_exact`](lean/Revertere.lean) · [`bv_classical_query_lower_bound`](lean/Revertere.lean) |
| 13 | the question | [`start_ne_halt`](lean/Revertere.lean) · [`ket_profile`](lean/Revertere.lean) · [`basis_rows`](lean/Revertere.lean) · [`question_return`](lean/Revertere.lean) · [`question_separates`](lean/Revertere.lean) · [`two_ports`](lean/Revertere.lean) · [`finer_reading`](lean/Revertere.lean) · [`roundTrip_bound`](lean/Revertere.lean) · [`basis_question`](lean/Revertere.lean) |
| 13 | R14, P = FQP | [`revP_subset_FQP`](lean/Revertere.lean) · [`FQP_subset_polyWork`](lean/Revertere.lean) · [`polyWork_subset_FQP`](lean/Revertere.lean) · [`p_eq_fqp`](lean/Revertere.lean) · [`fib_rung`](lean/Revertere.lean) · [`fib_ladder_exact`](lean/Revertere.lean) · [`fibStep_inv`](lean/Revertere.lean) · [`modRung_fibLifts`](lean/Revertere.lean) · [`modexp_fib_ladder`](lean/Revertere.lean) · [`sight_orbit_injective`](lean/Revertere.lean) |

## The proofs

The file `lean/Revertere.lean` uses Lean 4.35.0 with no library beyond its core. It has 274 declarations, 139 of them theorems, no `sorry` and no `Classical.choice`. The 75 theorems the paper names rest on `propext` and `Quot.sound` at most, and `evidence/lean_axioms.txt` keeps the report for each. `evidence/build.txt` records the build on arm64 macos.

## The run

`python3 verification/verify.py --check` compares the run with `verification/receipt.json`. It runs lawful words drawn at random out and back, braids ordinary programs and reads them, runs the bow of every one of the 40,346 bijections of worlds of one, two and three bits, finds every even numeral that is its own turn to be a numeral followed by its turn, takes the five letters of the figure down and back, and counts the figure by twelves through its two mirrors and all thirty-six words of two numerals. It then reads 45 counts of the paper again from the traces of frost and glean kept in `evidence`.

## The figure in glean

`make glean` gives `code/one.lean` to glean 0.8.0. The world is closed and its seal lists nothing foreign. Both laws are printed with their ways back, and three builds return on one digest. The borrowing of the second law is strung, the seal counts it so, and the checked build asks no number of it. `evidence/glean-one.txt` keeps the run.

## The kernel

`evidence/glean-kernel.txt` keeps the axiom reports of the kernel of glean 0.8.0 at its commit. `run_same`, `flat_back`, `strung_nothing`, `left_sound` and `returns_left` stand there beside `returns`, on `propext`, `Classical.choice` and `Quot.sound` at most. They prove Theorem R4 for glean's own statements, with their conditions, loops, stamps and looks.

## what the clock pays for

the machine has one finite control and two binary stacks. its first configuration contains the input. only a transition can halt with an answer. each row of the profile comes from an actual state. a nonzero subtree seen twice at one level counts once. the certificate covers the value of the compiled question within its step allowance. it permits a direct route to that value. evaluating the mathematical definition by enumerating all addresses has its own cost.

## What is lent

`evidence/glean-lent.json` keeps what glean 0.8.0 decided on the braids of the paper's measurements. The 94 programs of the graphics device have 93 borrowings and the 59,674 laws of the engine have 16,740, and every one is decided strung, out and back. The builds made for checking the 94 are asked nothing. glean's own example of a borrowing that is not strung is asked 8,192 numbers, and none of them is wrong.

## The refusals

`code/refused.lean` and `code/refused_worlds.lean` are glean 0.8.0's own fourteen laws and five worlds that would lose something or step out of a closed world. `python3 code/refused.py` gives them to glean, which refuses each where it stands, in the words above it, and says nothing else. The Internet-Draft requires these nineteen to be refused and names them letter for letter. `evidence/glean-refused.txt` keeps the run.

## The gate

`evidence/scribed` keeps the receipts of `scribed gate` for the paper and for the Internet-Draft.
