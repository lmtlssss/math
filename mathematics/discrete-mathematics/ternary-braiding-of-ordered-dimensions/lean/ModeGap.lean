import Mathlib.Tactic.Abel
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# Spectral separation and evolution of approximate modes

The all-time estimate uses only self-adjointness, commutation and norm
preservation. It avoids any choice of spectral windows. The short-time
estimate integrates the derivative after removing the scalar phase.
-/

noncomputable section
open scoped InnerProductSpace
namespace Thread.Mode

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

def residual (H : E →L[ℂ] E) (a : ℝ) (x : E) : E := H x - (a : ℂ) • x

/-- Moving the Hamiltonian from one vector to the other. -/
theorem residual_identity (H : E →L[ℂ] E)
    (hH : ∀ x y, ⟪H x, y⟫_ℂ = ⟪x, H y⟫_ℂ)
    (U : E →ₗᵢ[ℂ] E) (hU : ∀ x, H (U x) = U (H x))
    (a b : ℝ) (q r : E) :
    ((a - b : ℝ) : ℂ) * ⟪q, U r⟫_ℂ =
      ⟪q, U (residual H b r)⟫_ℂ - ⟪residual H a q, U r⟫_ℂ := by
  rw [residual, residual, map_sub, map_smul, inner_sub_right, inner_smul_right,
    inner_sub_left, inner_smul_left, Complex.conj_ofReal, hH, hU, Complex.ofReal_sub]
  ring

/-- A uniform bound for any linear isometry commuting with the Hamiltonian. -/
theorem gap [CompleteSpace E] (H : E →L[ℂ] E) (hH : IsSelfAdjoint H)
    (U : E →ₗᵢ[ℂ] E) (hU : ∀ x, H (U x) = U (H x))
    (a b : ℝ) (q r : E) :
    |a - b| * ‖⟪q, U r⟫_ℂ‖ ≤ ‖residual H a q‖ * ‖r‖ + ‖q‖ * ‖residual H b r‖ := by
  have hs (x y : E) : ⟪H x, y⟫_ℂ = ⟪x, H y⟫_ℂ := by
    have e := H.adjoint_inner_left y x
    rw [← ContinuousLinearMap.star_eq_adjoint, hH.star_eq] at e
    exact e
  have hx := congrArg norm (residual_identity H hs U hU a b q r)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs] at hx
  rw [hx, add_comm]
  exact (norm_sub_le _ _).trans
    (add_le_add (by simpa using norm_inner_le_norm (𝕜 := ℂ) q (U (residual H b r)))
      (by simpa using norm_inner_le_norm (𝕜 := ℂ) (residual H a q) (U r)))

theorem change_modes (U : E →ₗᵢ[ℂ] E) (v w q r : E) :
    ‖⟪v, U w⟫_ℂ - ⟪q, U r⟫_ℂ‖ ≤ ‖v - q‖ * ‖w‖ + ‖q‖ * ‖w - r‖ := by
  have he : ⟪v, U w⟫_ℂ - ⟪q, U r⟫_ℂ =
      ⟪v - q, U w⟫_ℂ + ⟪q, U (w - r)⟫_ℂ := by
    rw [inner_sub_left, map_sub, inner_sub_right]
    ring
  rw [he]
  exact (norm_add_le _ _).trans
    (add_le_add (by simpa using norm_inner_le_norm (𝕜 := ℂ) (v - q) (U w))
      (by simpa only [U.norm_map] using norm_inner_le_norm (𝕜 := ℂ) q (U (w - r))))

/-- The bound on original vectors even when only their lifts satisfy small residuals. -/
theorem lifted_gap [CompleteSpace E] (H : E →L[ℂ] E) (hH : IsSelfAdjoint H)
    (U : E →ₗᵢ[ℂ] E) (hU : ∀ x, H (U x) = U (H x))
    {a b : ℝ} (hab : a ≠ b) (v w q r : E) :
    ‖⟪v, U w⟫_ℂ‖ ≤ ‖v - q‖ * ‖w‖ + ‖q‖ * ‖w - r‖ +
      (‖residual H a q‖ * ‖r‖ + ‖q‖ * ‖residual H b r‖) / |a - b| := by
  have hb := gap H hH U hU a b q r
  have hc := change_modes U v w q r
  have hm := (le_div_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hab))).mpr
    ((mul_comm _ _).trans_le hb)
  linarith [norm_sub_norm_le ⟪v, U w⟫_ℂ ⟪q, U r⟫_ℂ]

open Complex

/-- Scalar phase with the sign chosen to cancel a mode's own evolution. -/
def rotate (a t : ℝ) : ℂ := Complex.exp (↑(a * t) * I)

theorem rotate_norm (a t : ℝ) : ‖rotate a t‖ = 1 := norm_exp_ofReal_mul_I _

theorem rotate_deriv (a t : ℝ) :
    HasDerivAt (rotate a) (rotate a t * ((a : ℂ) * I)) t := by
  have hd : HasDerivAt (fun x : ℝ => a * x) a t := by
    simpa using (hasDerivAt_id' t).const_mul a
  exact (hd.ofReal_comp.mul_const I).cexp

theorem quasimode_bound (H : E →L[ℂ] E) (U : ℝ → E →ₗᵢ[ℂ] E)
    (hu : ∀ x, U 0 x = x)
    (hd : ∀ x t, HasDerivAt (fun s => U s x) (-I • U t (H x)) t)
    (a : ℝ) (q : E) {t : ℝ} (ht : 0 ≤ t) :
    ‖U t q - rotate a (-t) • q‖ ≤ t * ‖residual H a q‖ := by
  let f : ℝ → E := fun s => rotate a s • U s q
  let f' : ℝ → E := fun s => rotate a s • (-I • U s (residual H a q))
  have hf (x : ℝ) : HasDerivAt f (f' x) x := by
    have he := (rotate_deriv a x).smul (hd q x)
    change HasDerivAt f _ x at he
    convert he using 1
    unfold f' residual
    rw [map_sub, map_smul]
    module
  have hp (x : ℝ) : ‖f' x‖ ≤ ‖residual H a q‖ := by
    simp [f',norm_smul,rotate_norm]
  have hb := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun x _ => (hf x).hasDerivWithinAt)
    (fun x _ => hp x) t (show t ∈ Set.Icc 0 t from ⟨ht, le_rfl⟩)
  have h0 : f 0 = q := by simp [f,rotate,hu]
  have hneg : rotate a t * rotate a (-t) = 1 := by
    rw [rotate, rotate, ← Complex.exp_add, mul_neg, Complex.ofReal_neg, neg_mul,
      add_neg_cancel,Complex.exp_zero]
  rw [h0, sub_zero, mul_comm] at hb
  have hmul := norm_smul (rotate a t) (U t q - rotate a (-t) • q)
  rw [rotate_norm, one_mul, smul_sub, smul_smul, hneg, one_smul] at hmul
  exact hmul.symm.trans_le hb

/-- Undo the auxiliary lift after finite time. -/
theorem lifted_evolution (H : E →L[ℂ] E) (U : ℝ → E →ₗᵢ[ℂ] E)
    (hu : ∀ x, U 0 x = x)
    (hd : ∀ x t, HasDerivAt (fun s => U s x) (-I • U t (H x)) t)
    (a : ℝ) (v q : E) {t : ℝ} (ht : 0 ≤ t) :
    ‖U t v - rotate a (-t) • v‖ ≤ 2 * ‖v - q‖ + t * ‖residual H a q‖ := by
  have he : U t v - rotate a (-t) • v = U t (v - q) +
      (U t q - rotate a (-t) • q) - rotate a (-t) • (v - q) := by
    rw [map_sub, smul_sub]
    abel
  rw [he]
  apply (norm_sub_le _ _).trans
  rw [norm_smul,rotate_norm,one_mul]
  have hx := norm_add_le (U t (v - q)) (U t q - rotate a (-t) • q)
  rw [(U t).norm_map] at hx
  linarith [quasimode_bound H U hu hd a q ht]

/-- Only the two diagonal terms can contribute appreciably when both
off-diagonal terms are small. Coefficients need not be real. -/
theorem two_mode_bound (U : E →ₗᵢ[ℂ] E) (x y : E)
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (a b c d : ℂ) (ε η : ℝ)
    (hxy : ‖⟪x, U y⟫_ℂ‖ ≤ ε) (hyx : ‖⟪y, U x⟫_ℂ‖ ≤ η) :
    ‖⟪a • x + b • y, U (c • x + d • y)⟫_ℂ‖ ≤
      ‖a‖ * ‖c‖ + ‖b‖ * ‖d‖ + ‖a‖ * ‖d‖ * ε + ‖b‖ * ‖c‖ * η := by
  have hxx : ‖⟪x, U x⟫_ℂ‖ ≤ 1 := by
    simpa [hx] using (norm_inner_le_norm (𝕜 := ℂ) x (U x))
  have hyy : ‖⟪y, U y⟫_ℂ‖ ≤ 1 := by
    simpa [hy] using (norm_inner_le_norm (𝕜 := ℂ) y (U y))
  rw [inner_add_left, inner_smul_left, inner_smul_left]
  simp only [map_add, map_smul, inner_add_right,
    inner_smul_right]
  apply (norm_add_le _ _).trans
  simp only [norm_mul, RCLike.norm_conj]
  have h1 := calc
    ‖c * ⟪x, U x⟫_ℂ + d * ⟪x, U y⟫_ℂ‖ ≤
      ‖c * ⟪x, U x⟫_ℂ‖ + ‖d * ⟪x, U y⟫_ℂ‖ := norm_add_le _ _
    _ ≤ ‖c‖ * 1 + ‖d‖ * ε := by
      rw [norm_mul, norm_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left hxx (norm_nonneg _))
        (mul_le_mul_of_nonneg_left hxy (norm_nonneg _))
  have h2 := calc
    ‖c * ⟪y, U x⟫_ℂ + d * ⟪y, U y⟫_ℂ‖ ≤
      ‖c * ⟪y, U x⟫_ℂ‖ + ‖d * ⟪y, U y⟫_ℂ‖ := norm_add_le _ _
    _ ≤ ‖c‖ * η + ‖d‖ * 1 := by
      rw [norm_mul, norm_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left hyx (norm_nonneg _))
        (mul_le_mul_of_nonneg_left hyy (norm_nonneg _))
  apply (add_le_add (mul_le_mul_of_nonneg_left h1 (norm_nonneg a))
    (mul_le_mul_of_nonneg_left h2 (norm_nonneg b))).trans
  apply le_of_eq
  ring

end Thread.Mode
