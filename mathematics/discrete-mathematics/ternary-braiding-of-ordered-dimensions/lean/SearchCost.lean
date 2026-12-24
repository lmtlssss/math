import SourceLaw
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! A common driver cannot determine a marked vertex in constant
oracle action, even with an arbitrary bounded self-adjoint exterior. -/
noncomputable section
namespace Thread.SearchCost
open Interaction Tails Real
open scoped InnerProductSpace
attribute [local instance] InnerProductSpace.complexToReal
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {n : ℕ}

theorem skew {A : E →L[ℂ] E} (h : IsSelfAdjoint A) : Conservative (generator A) := by
  intro z
  have hz := (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp h).im_inner_self_apply z
  change (inner ℂ z (A z)).im = 0 at hz
  rw [real_inner_eq_re_inner ℂ]
  change (inner ℂ z ((-Complex.I) • A z)).re = 0
  simp [inner_smul_right,Complex.mul_re,hz]

def bundle {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (f : Fin n → X) :
    PiLp 2 (fun _ : Fin n => X) := WithLp.toLp 2 f

theorem size {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (f : Fin n → X) :
    ‖bundle f‖ ^ 2 = ∑ i, ‖f i‖ ^ 2 := PiLp.norm_sq_eq_of_L2 _ _

theorem cost {A : E →L[ℂ] E} (hA : IsSelfAdjoint A)
    {H : Fin n → E →L[ℂ] E} (hH : ∀ i, IsSelfAdjoint (H i))
    (e : Fin n → E) (he : Orthonormal ℂ e) (γ : ℝ)
    (mark : ∀ i x, H i x = A x + ((γ : ℂ) * ⟪e i,x⟫_ℂ) • e i)
    (z : E) (hz : ‖z‖ = 1) {T : ℝ} (ht : 0 ≤ T) :
    √(∑ i, ‖⟪e i,evolution (H i) (hH i) T z⟫_ℂ‖^2) ≤ 1 + |γ| * T := by
  let v := fun t => evolution A hA t z
  let u := fun t i => evolution (H i) (hH i) t z
  let d := fun t i => frame (generator (H i)) t (u t i - v t)
  let r := fun t i => frame (generator (H i)) t
    (-Complex.I • (((γ : ℂ) * ⟪e i,v t⟫_ℂ) • e i))
  have hd (t : ℝ) : HasDerivAt d (r t) t := by
    apply hasDerivAt_pi.mpr
    intro i
    have h := frame_deriv (generator (H i))
      ((evolution_deriv (H i) (hH i) z t).sub (evolution_deriv A hA z t))
    change HasDerivAt (fun s => d s i) (frame (generator (H i)) t
      ((-Complex.I) • H i (u t i) - (-Complex.I) • A (v t) -
      (-Complex.I) • H i (u t i - v t))) t at h
    rw [map_sub (H i),mark i (v t),smul_sub,smul_add] at h
    convert h using 1
    unfold r
    congr 1
    module
  have dh (t : ℝ) : HasDerivAt (fun s => bundle (d s)) (bundle (r t)) t :=
    ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => E)).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt
      t (hd t))
  have hv (t : ℝ) : ‖v t‖ = 1 := (LinearIsometryEquiv.norm_map _ _).trans hz
  have dr (t : ℝ) : ‖bundle (r t)‖ ≤ |γ| := by
    rw [← sq_le_sq₀ (norm_nonneg _) (abs_nonneg _),size]
    have b := Orthonormal.sum_inner_products_le (s := Finset.univ) (v t) he
    rw [hv,one_pow] at b
    simp only [r,frame_norm (skew (hH _)), norm_smul, norm_neg, Complex.norm_I,one_mul, norm_mul,
      Complex.norm_real,Real.norm_eq_abs,he.1,mul_one,mul_pow,← Finset.mul_sum]
    exact mul_le_of_le_one_right (sq_nonneg _) b
  have hb := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun t _ => (dh t).hasDerivWithinAt) (fun t _ => dr t)
    T (show T ∈ Set.Icc 0 T from ⟨ht, le_rfl⟩)
  have h0 : bundle (d 0) = 0 := by ext i; simp [bundle,d,u,v,evolution_zero]
  rw [h0,sub_zero,sub_zero] at hb
  let a := bundle (fun i => ⟪e i,v T⟫_ℂ)
  let b := bundle (fun i => ⟪e i,u T i⟫_ℂ)
  have ha : ‖a‖ ≤ 1 := by
    rw [← sq_le_sq₀ (norm_nonneg _) zero_le_one, ← hv T, size]
    exact Orthonormal.sum_inner_products_le (v T) he
  have hab : ‖b-a‖ ≤ ‖bundle (d T)‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), PiLp.norm_sq_eq_of_L2,size]
    apply Finset.sum_le_sum
    intro i _
    change ‖⟪e i,u T i⟫_ℂ - ⟪e i,v T⟫_ℂ‖ ^ 2 ≤ ‖frame (generator (H i)) T (u T i - v T)‖ ^ 2
    rw [← inner_sub_right, frame_norm (skew (hH i))]
    apply pow_le_pow_left₀ (norm_nonneg _)
    simpa only [he.1 i,one_mul] using norm_inner_le_norm (𝕜 := ℂ) (e i) (u T i - v T)
  have hfin : ‖b‖ ≤ 1 + |γ| * T := by
    simpa only [add_sub_cancel] using
      (norm_add_le a (b-a)).trans (add_le_add ha (hab.trans hb))
  exact (PiLp.norm_eq_of_L2 b).symm.trans_le hfin

theorem lower_bound {A : E →L[ℂ] E} (hA : IsSelfAdjoint A)
    {H : Fin n → E →L[ℂ] E} (hH : ∀ i, IsSelfAdjoint (H i))
    (e : Fin n → E) (he : Orthonormal ℂ e) (γ : ℝ)
    (mark : ∀ i x, H i x = A x + ((γ : ℂ) * ⟪e i,x⟫_ℂ) • e i)
    (z : E) (hz : ‖z‖ = 1) {T p : ℝ} (ht : 0 ≤ T)
    (hp : ∀ i, p ≤ ‖⟪e i,evolution (H i) (hH i) T z⟫_ℂ‖^2) :
    √(n*p) - 1 ≤ |γ| * T := by
  have h := Finset.sum_le_sum (s := Finset.univ) fun i _ => hp i
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  have v := (Real.sqrt_le_sqrt h).trans (cost hA hH e he γ mark z hz ht)
  linarith

end Thread.SearchCost

