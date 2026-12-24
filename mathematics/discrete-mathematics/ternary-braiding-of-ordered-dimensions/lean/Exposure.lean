import HalfCrossing
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-!
# Exposure of the clique search to an exterior

The analytic input is an interaction-frame path starting at zero with
derivative bounded by the entrance source of the bare orbit. We integrate
the two quadratures, then project orthogonally away from the ideal target.
No bound on the internal generator of the exterior enters the estimate.
-/
noncomputable section
open Set Real Submodule
open scoped InnerProductSpace
namespace Thread.Exposure

variable {n : ℕ}

def searchTime (n : ℕ) : ℝ := π / (2 * √(n : ℝ))

theorem search_angle (hn : 0 < n) :
    √(n : ℝ) * searchTime n = π / 2 := by
  have h : 0 < √(n : ℝ) := by positivity
  unfold searchTime
  field_simp

/-- Integral of the two components of the source envelope. -/
def primitive (n : ℕ) (a b t : ℝ) : ℝ :=
  (sin (√(n : ℝ) * t) * a + (1 - cos (√(n : ℝ) * t)) * b) / √(n : ℝ)

theorem primitive_deriv (hn : 0 < n) (a b t : ℝ) :
    HasDerivAt (primitive n a b)
      (cos (√(n : ℝ) * t) * a + sin (√(n : ℝ) * t) * b) t := by
  have h : 0 < √(n : ℝ) := by positivity
  have hd : HasDerivAt (fun x : ℝ => √(n : ℝ) * x) (√(n : ℝ)) t := by
    simpa using (hasDerivAt_id' t).const_mul (√(n : ℝ))
  unfold primitive
  convert ((hd.sin.mul_const a).add ((hd.cos.const_sub 1).mul_const b)).div_const
    (√(n : ℝ)) using 1
  field_simp

section Path

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem state_error (hn : 0 < n) {d d' : ℝ → G} {a b : ℝ}
    (hd : ∀ t, HasDerivAt d (d' t) t) (hd0 : d 0 = 0)
    (hv : ∀ t ∈ Icc 0 (searchTime n), ‖d' t‖ ≤
      cos (√(n : ℝ) * t) * a + sin (√(n : ℝ) * t) * b) :
    ‖d (searchTime n)‖ ≤ (a + b) / √(n : ℝ) := by
  have hT : searchTime n ∈ Icc 0 (searchTime n) := by
    exact ⟨by unfold searchTime; positivity, le_rfl⟩
  have h := derivative_fence hd (primitive_deriv hn a b) hd0
    (by simp [primitive]) hv _ hT
  simpa [primitive, search_angle hn] using h

end Path

/-- The orbit source norm is bounded by the two separate quadratures. -/
theorem source_bound {K : Type*} [NormedAddCommGroup K] [NormedSpace ℂ K]
    (hn : 0 < n) (vs vw : K) {t : ℝ} (ht : t ∈ Icc 0 (searchTime n)) :
    ‖(cos (√(n : ℝ) * t) : ℂ) • vs -
       (Complex.I * (sin (√(n : ℝ) * t) : ℂ)) • vw‖ ≤
      cos (√(n : ℝ) * t) * ‖vs‖ + sin (√(n : ℝ) * t) * ‖vw‖ := by
  have hlo : 0 ≤ √(n : ℝ) * t := mul_nonneg (sqrt_nonneg _) ht.1
  have hhi : √(n : ℝ) * t ≤ π / 2 :=
    (mul_le_mul_of_nonneg_left ht.2 (sqrt_nonneg _)).trans_eq (search_angle hn)
  have hc := cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [pi_pos]) hhi
  have hs := sin_nonneg_of_nonneg_of_le_pi hlo (by linarith [pi_pos])
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, norm_smul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
    Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hc, abs_of_nonneg hs]

/-- Lost probability is controlled by distance to any scalar multiple of the target. -/
theorem target_loss {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {w x : E} (hw : ‖w‖ = 1) (hx : ‖x‖ = 1) (α : ℂ) :
    1 - ‖inner ℂ w x‖ ^ 2 ≤ ‖x - α • w‖ ^ 2 := by
  have hP := norm_sq_eq_add_norm_sq_starProjection x (ℂ ∙ w)
  rw [hx, starProjection_unit_singleton ℂ hw, norm_smul, hw, mul_one, one_pow] at hP
  have hQ := (ℂ ∙ w)ᗮ.norm_starProjection_apply_le (x - α • w)
  rw [map_sub, map_smul, starProjection_orthogonalComplement_singleton_eq_zero,
    smul_zero, sub_zero] at hQ
  rw [show 1 - ‖inner ℂ w x‖ ^ 2 = ‖(ℂ ∙ w)ᗮ.starProjection x‖ ^ 2 by linarith]
  exact pow_le_pow_left₀ (norm_nonneg _) hQ 2

/-- Bound using the norm envelope alone, for a general real normed error path. -/
theorem probability_envelope {E G : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (hn : 0 < n) {d d' : ℝ → G} {a b : ℝ}
    (hd : ∀ t, HasDerivAt d (d' t) t) (hd0 : d 0 = 0)
    (hv : ∀ t ∈ Icc 0 (searchTime n), ‖d' t‖ ≤
      cos (√(n : ℝ) * t) * a + sin (√(n : ℝ) * t) * b)
    {w x : E} (hw : ‖w‖ = 1) (hx : ‖x‖ = 1) (α : ℂ)
    (hT : ‖x - α • w‖ ≤ ‖d (searchTime n)‖) :
    1 - ‖inner ℂ w x‖ ^ 2 ≤ (a + b)^2 / n := by
  have h := state_error hn hd hd0 hv
  have hh := (target_loss hw hx α).trans (pow_le_pow_left₀ (norm_nonneg _) (hT.trans h) 2)
  rwa [div_pow, Real.sq_sqrt (by positivity : 0 ≤ (n : ℝ))] at hh

/-- The vectors vs and vw are the entrance profiles of the uniform and marked states. -/
theorem probability_bound {E K G : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup K] [NormedSpace ℂ K]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (hn : 0 < n) {d d' : ℝ → G}
    (hd : ∀ t, HasDerivAt d (d' t) t) (hd0 : d 0 = 0)
    (vs vw : K)
    (hv : ∀ t ∈ Icc 0 (searchTime n), ‖d' t‖ ≤
       ‖(cos (√(n : ℝ) * t) : ℂ) • vs -
       (Complex.I * (sin (√(n : ℝ) * t) : ℂ)) • vw‖)
    {w x : E} (hw : ‖w‖ = 1) (hx : ‖x‖ = 1) (α : ℂ)
    (hT : ‖x - α • w‖ ≤ ‖d (searchTime n)‖) :
    1 - ‖inner ℂ w x‖ ^ 2 ≤ (‖vs‖ + ‖vw‖)^2 / n := by
  exact probability_envelope hn hd hd0
    (fun t ht => (hv t ht).trans (source_bound hn vs vw ht)) hw hx α hT

end Thread.Exposure
