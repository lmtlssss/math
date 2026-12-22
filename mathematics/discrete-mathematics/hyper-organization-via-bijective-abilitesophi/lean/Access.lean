import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.Trace

/-! Exact two-call implementation on a pair of registers in coefficient-matrix form.
Rows and columns index the first and second register. Exchanging them transposes
the amplitude matrix. Each multiplication on the left is one call on register one. -/
noncomputable section
namespace Abilitesophi.Access
open Matrix
open scoped Matrix ComplexConjugate
variable {ι : Type} [Fintype ι] [DecidableEq ι]

abbrev M (ι : Type) := Matrix ι ι ℂ
def combined (U R : M ι) := U * R * Uᴴᵀ
def exchange (use : Bool) (R : M ι) : M ι := if use then Rᵀ else R

def schedule (U R : M ι) (on rev : Bool) : M ι :=
  exchange rev (U * exchange on (Uᴴ * exchange on (exchange rev R)))

theorem branches (U R : M ι) (hu : U * Uᴴ = 1) (on rev : Bool) :
    schedule U R on rev =
      if on then if rev then combined Uᴴ R else combined U R else R := by
  cases on <;> cases rev <;>
    simp [schedule, exchange, combined, transpose_mul, ← Matrix.mul_assoc, hu]

theorem back (U R : M ι) (hu : U * Uᴴ = 1) (hv : Uᴴ * U = 1) :
    combined Uᴴ (combined U R) = R := by
  unfold combined
  rw [conjTranspose_conjTranspose, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hv, one_mul,
    Matrix.mul_assoc, ← transpose_mul, hu, transpose_one, mul_one]

def ip (A B : M ι) := Matrix.trace (Aᴴ * B)

theorem first (U R S : M ι) (hv : Uᴴ * U = 1) :
    ip (U * R) (U * S) = ip R S := by
  unfold ip
  rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ, hv, one_mul]

omit [DecidableEq ι] in
theorem swap (R S : M ι) : ip Rᵀ Sᵀ = ip R S := by
  unfold ip
  simp only [trace, diag_apply, Matrix.mul_apply, conjTranspose_apply, transpose_apply]
  rw [Finset.sum_comm]

omit [DecidableEq ι] in
theorem fixed_swap (c : Bool) (R S : M ι) :
    ip (exchange c R) (exchange c S) = ip R S := by
  cases c
  · rfl
  · exact swap R S

theorem norm_preserving (U R S : M ι) (hu : U * Uᴴ = 1) (hv : Uᴴ * U = 1) (on rev : Bool) :
    ip (schedule U R on rev) (schedule U S on rev) = ip R S := by
  have hw : Uᴴᴴ * Uᴴ = 1 := by rw [conjTranspose_conjTranspose, hu]
  unfold schedule
  rw [fixed_swap, first _ _ _ hv, fixed_swap, first _ _ _ hw, fixed_swap, fixed_swap]

def blank (b : ι) : M ι := Matrix.of fun i j => if i = b ∧ j = b then 1 else 0

theorem amplitude (U : M ι) (b i j : ι) :
    combined U (blank b) i j = U i b * star (U b j) := by
  unfold combined
  rw [Matrix.mul_apply, Finset.sum_eq_single b]
  · simp [blank, Matrix.mul_apply]
  · intro k _ hk
    simp [blank, Matrix.mul_apply, hk]
  · simp

theorem label_weight (U : M ι) (hu : U * Uᴴ = 1) (b i : ι) :
    (∑ j, combined U (blank b) i j * star (combined U (blank b) i j)) =
      U i b * star (U i b) := by
  have row : (∑ j, U b j * star (U b j)) = 1 := by
    simpa [Matrix.mul_apply] using congrArg (fun M => M b b) hu
  simp only [amplitude, star_mul, star_star]
  calc
    _ = ∑ j, (U i b * star (U i b)) * (U b j * star (U b j)) := by
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = _ := by rw [← Finset.mul_sum, row, mul_one]

end Abilitesophi.Access
