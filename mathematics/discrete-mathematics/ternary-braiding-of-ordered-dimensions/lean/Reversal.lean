import Distinguish

/-! Read a phase sign and return the entire input vector, with the
classical result retained. Only the one specified wire is measured. -/
noncomputable section
namespace Thread
open Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def braid (i : ι) (f : (ι → Bool) → ℂ) (y : ι → Bool) : ℂ :=
  walsh f ((parityWire i).symm y)

def unbraid (i : ι) (f : (ι → Bool) → ℂ) : (ι → Bool) → ℂ :=
  walsh fun w => f (parityWire i w)

theorem braid_inverse (i : ι) :
    Function.LeftInverse (unbraid i) (braid i) ∧ Function.RightInverse (unbraid i) (braid i) := by
  constructor
  · intro f; simp [unbraid,braid]
  · intro f; ext1 y; simp [unbraid,braid]

def branch (i : ι) (a : Bool) (f : (ι → Bool) → ℂ) (y : ι → Bool) : ℂ :=
  if y i = a then f y else 0

theorem select_branch (i : ι) (b a : Bool) :
    branch i a (braid i (ghz ι b)) = if a = b then braid i (ghz ι b) else 0 := by
  funext y
  by_cases h : y i = b
  · simp [branch,h,eq_comm,ite_apply]
  · have he : braid i (ghz ι b) y = 0 := not_ne_iff.mp (mt (readout_support i b y).mp h)
    simp [branch,he,ite_apply]

/-- Both measured branches as unnormalized vectors, after reversing the circuit. -/
theorem nondemolition (i : ι) (b a : Bool) :
    unbraid i (branch i a (braid i (ghz ι b))) = if a = b then ghz ι b else 0 := by
  rw [select_branch]
  split
  · exact (braid_inverse i).1 _
  · exact walsh_zero

/-- The readout can move to any wire, including one used in an earlier read. -/
theorem reread (i j : ι) (b : Bool) :
    braid j (unbraid i (branch i b (braid i (ghz ι b)))) = readout j b := by
  rw [nondemolition,ite_eq_left rfl]
  rfl

/-- Each classical postprocessing of direction probabilities has identical law. -/
theorem classical_record [Nonempty ι] {β : Type} (K : (ι → Bool) → β → ℝ) (a : β) :
    (∑ c, ‖ghz ι false c‖^2 * K c a) = ∑ c, ‖ghz ι true c‖^2 * K c a := by
  simp_rw [direction_probability]

theorem proper_record (s : Finset ι) (hs : s ≠ univ) (i : ι)
    {β : Type} (observe : ((↥s → Bool) → (↥s → Bool) → ℂ) → β) :
    observe (reducedGHZ (Equiv.sumCompl (fun j => j ∈ s)) false) =
    observe (reducedGHZ (Equiv.sumCompl (fun j => j ∈ s)) true) := by
  exact congrArg observe (funext fun x => funext fun y => (distinguish_set s hs i).2.2.1 x y)

end Thread
