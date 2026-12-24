# Verification

[Lean 4.35.0](lean/lean-toolchain) · [1 module](lean/Revertere.lean) · [114 declarations](evidence/declarations.txt) · [Axioms](evidence/lean_axioms.txt) · [Build](evidence/build.txt) · [Run](evidence/verification.txt)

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

## The proofs

The file `lean/Revertere.lean` uses Lean 4.35.0 with no library beyond its core. It has 114 declarations, 67 of them theorems, no `sorry` and no `Classical.choice`. The 35 theorems the paper names rest on `propext` and `Quot.sound` at most, and `evidence/lean_axioms.txt` keeps the report for each. `evidence/build.txt` records the build on arm64 macOS and on x86-64 Linux, from one commit of Lean, with the same 35 reports on both.

## The run

`python3 verification/verify.py --check` compares the run with `verification/receipt.json`. It runs lawful words drawn at random out and back, braids ordinary programs and reads them, runs the bow of every one of the 40,346 bijections of worlds of one, two and three bits, finds every even numeral that is its own turn to be a numeral followed by its turn, and takes the five letters of the figure down and back. It then reads 39 counts of the paper again from the traces of frost and glean kept in `evidence`.

## The figure in glean

`make glean` gives `code/one.lean` to glean 0.7.0. The world is closed and its seal lists nothing foreign. Both laws are printed with their ways back, three builds return on one digest, and the checked build asks for the two numbers of the borrowing and finds neither wrong. `evidence/glean-one.txt` keeps the run.

## The refusals

`code/refused.lean` and `code/refused_worlds.lean` are glean 0.7.0's own fourteen laws and five worlds that would lose something or step out of a closed world. `python3 code/refused.py` gives them to glean, which refuses each where it stands, in the words above it, and says nothing else. The Internet-Draft requires these nineteen to be refused and names them letter for letter. `evidence/glean-refused.txt` keeps the run.

## The gate

`evidence/scribed` keeps the receipts of `scribed gate` for the paper and for the Internet-Draft.
