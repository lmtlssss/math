import Coherent
import Radial
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Joint realization of the base reading and all its requested first variations.
The finite dimension here depends on the list of inputs and requested directions. -/
noncomputable section
namespace Abilitesophi.Assembly
open Real Finset MeasureTheory
open scoped RealInnerProductSpace
open Abilitesophi.Coherent

variable {I J E : Type} [Fintype I] [Fintype J]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

abbrev Idx (I J : Type) := I × Option J

theorem simultaneous (z : I → E) (h : I → J → E) (a : I → J → ℝ)
    {r : ℝ} (hr : 0 < r) :
    ∃ (B : I → Idx I J → ℝ) (W : I → J → Idx I J → ℝ),
    (∀ i, ∑ k, B i k ^ 2 = 1) ∧
    (∀ i j, ∑ k, W i j k ^ 2 = (a i j)^2 + ‖h i j‖^2/r) ∧
    (∀ i l j, ∑ k, W i j k * B l k =
      exp (-(r/2)*‖z i-z l‖^2) * (a i j + ⟪h i j, z l - z i⟫)) := by
  let X (p : Idx I J) := √r • z p.1
  let H (p : Idx I J) := p.2.elim (0:E) (fun j => (√r)⁻¹ • h p.1 j)
  let A (p : Idx I J) := p.2.elim (1:ℝ) (fun j => a p.1 j - ⟪h p.1 j, z p.1⟫)
  obtain ⟨w, hw⟩ := realization X H A
  refine ⟨(fun i => w (i,none)), (fun i j => w (i,some j)), ?_, ?_, ?_⟩
  · intro i
    simp only [sq, hw]
    simp [A,H,pair,gauss_diag]
  · intro i j
    simp only [sq,hw,X,H,A,Option.elim]
    rw [scaled_norm _ _ _ r hr, sub_add_cancel, sq, sq]
  · intro i l j
    simp only [hw,X,H,A,Option.elim]
    rw [scaled_readout _ _ _ _ r hr, norm_sub_sq_real, inner_sub_right]
    rw [sub_eq_add_neg (a i j), add_assoc, add_comm (-⟪h i j, z i⟫), ← sub_eq_add_neg, sub_add_eq_add_sub]

abbrev Ray := Lp ℝ 2 Radial.ray
abbrev Space (J : Type) [Fintype J] := PiLp 2 (fun _ : J => Ray)

def fieldAt (x : J → ℝ) (hx : ∀ j, 0 ≤ x j) : Space J :=
  WithLp.toLp 2 (fun j => Radial.Phi (hx j))

variable [DecidableEq J]

def put (j : J) (u : Ray) : Space J :=
  WithLp.toLp 2 (fun k => if k = j then u else 0)

theorem local_pair (j : J) (u : Ray) (v : Space J) :
    ⟪put j u,v⟫ = ⟪u,v j⟫ := by
  rw [PiLp.inner_apply, Finset.sum_eq_single j]
  · simp [put]
  · intro k _ h
    simp [put, h]
  · simp

theorem local_norm (j : J) (u : Ray) : ‖put j u‖^2 = ‖u‖^2 := by
  rw [← real_inner_self_eq_norm_sq, local_pair]
  simp [put]

/-- All labels and all preparations share one finite auxiliary space. -/
theorem labeled (x : I → J → ℝ) (hx : ∀ i j, 0 ≤ x i j)
    (h : I → J → Ray) (a : I → J → ℝ) {r : ℝ} (hr : 0 < r) :
    ∃ (B : I → Idx I J → ℝ) (W : I → J → Idx I J → ℝ),
    (∀ i, ∑ k, B i k ^ 2 = 1) ∧
    (∀ i j, ∑ k, W i j k ^ 2 = (a i j)^2 + ‖h i j‖^2/r) ∧
    (∀ i l j, ∑ k, W i j k * B l k =
      exp (-(r/2)*‖fieldAt (x i) (hx i) - fieldAt (x l) (hx l)‖^2) *
      (a i j + ⟪h i j, Radial.Phi (hx l j) - Radial.Phi (hx i j)⟫)) := by
  obtain ⟨B, W, hb, hw, hp⟩ := simultaneous (fun i => fieldAt (x i) (hx i))
    (fun i j => put j (h i j)) a hr
  refine ⟨B,W,hb,?_,?_⟩
  · simpa only [local_norm] using hw
  · intro i l j
    rw [hp, local_pair]
    rfl

theorem entropy_family (x : I → J → ℝ) (hx : ∀ i j, 0 ≤ x i j)
    {r : ℝ} (hr : 0 < r) :
    ∃ (B : I → Idx I J → ℝ) (W : I → J → Idx I J → ℝ),
    (∀ i, ∑ k, B i k ^ 2 = 1) ∧
    (∀ i j, ∑ k, W i j k ^ 2 = (x i j * (1 + log (x i j ^ 2))) ^ 2 +
      ‖Radial.U (hx i j)‖^2/r) ∧
    (∀ i l j, ∑ k, W i j k * B l k =
      exp (-(r/2)*‖fieldAt (x i) (hx i) - fieldAt (x l) (hx l)‖^2) *
      (x i j * (if x i j^2 = x l j^2 then 1 + log (x i j^2)
         else (x i j^2 * log (x i j^2) - x l j^2 * log (x l j^2))/(x i j^2 - x l j^2)))) := by
  obtain ⟨B,W,hb,hw,hp⟩ := labeled x hx (fun i j => Radial.U (hx i j))
    (fun i j => x i j * (1 + log (x i j ^ 2))) hr
  refine ⟨B,W,hb,hw,?_⟩
  intro i l j
  rw [hp, Radial.entropy_quotient]

theorem setup_family (x : I → J → ℝ) (hx : ∀ i j, 0 ≤ x i j)
    {r : ℝ} (hr : 0 < r) :
    ∃ (B : I → Idx I J → ℝ) (W : I → J → Idx I J → ℝ),
    (∀ i, ∑ k, B i k ^ 2 = 1) ∧
    (∀ i j, ∑ k, W i j k ^ 2 = ‖Radial.V (hx i j)‖^2/r) ∧
    (∀ i l j, ∑ k, W i j k * B l k =
      exp (-(r/2)*‖fieldAt (x i) (hx i) - fieldAt (x l) (hx l)‖^2) *
      (x i j * (if x i j^2 = x l j^2 then 0
        else ‖Radial.Phi (hx i j) - Radial.Phi (hx l j)‖^2/(x i j^2 - x l j^2)))) := by
  obtain ⟨B,W,hb,hw,hp⟩ := labeled x hx (fun i j => Radial.V (hx i j))
    (fun _ _ => 0) hr
  refine ⟨B,W,hb,?_,?_⟩
  · simpa only [sq (0:ℝ), zero_mul, zero_add] using hw
  · intro i l j
    rw [hp,zero_add,Radial.setup_quotient]

end Abilitesophi.Assembly
