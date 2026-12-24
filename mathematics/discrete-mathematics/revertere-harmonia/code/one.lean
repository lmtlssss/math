import glean.speak
open glean

/-! the figure of revertere harmonia, in glean. the word is 29, and 29 turned reads 67. above the turn stands 4 and
below it 33. the word is taken from its turn; the place goes down by the word and is taken from the turn; the place
comes up by the word and is taken from the turn. a unit is left, and the way back strings 67 from it.
(revertere harmonia, theorem r10) -/

world one closed where
  registers
    place[k < 1]  : i64           -- what stands above the turn: 4
    word[k < 1]   : i64           -- 29
    turned[k < 1] : i64           -- 29 turned: 67
    t[k] : i64 lent               -- a wire: nothing before it is borrowed and nothing after

/-- the way down: 4 and 29 are 33 -/
part down of one { place[0] += word[0] }
/-- 67 less 29, less 33, less 4 -/
law figure() of one {
  turned[0] -= word[0]
  do down
  turned[0] -= place[0]
  undo down
  turned[0] -= place[0]
}
/-- what stands below, made on a lent wire -/
part below of one { t[0] += place[0]  t[0] += word[0] }
/-- the same reading with the place left where it stands: braid, reading, way back -/
law figure_lent() of one {
  turned[0] -= word[0]
  borrow t[1] { do below  turned[0] -= t[0]  undo below }
  turned[0] -= place[0]
}
def main : IO Unit := speak "" one [figure.c, figure_lent.c]
