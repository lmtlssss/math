import Rays
noncomputable section
open InnerProductSpace Submodule
namespace Thread.Rays
variable {n : ℕ}

theorem star_r (u v : Space n) : star (r u v) = r v u := by
  rw [ContinuousLinearMap.star_eq_adjoint]; exact adjoint_rankOne _ _

theorem star_F (n : ℕ) : star (F n).starProjection = (F n).starProjection :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr (starProjection_isSymmetric _)

theorem star_C (n : ℕ) : star (C n) = C n :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr (starProjection_isSymmetric _)

theorem star_D (n : ℕ) : star (D n) = D n :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr (starProjection_isSymmetric _)

theorem selfAdjoint_K0 (w : Fin n) : IsSelfAdjoint (K0 w) := by
  have rr (u : Space n) : IsSelfAdjoint (r u u) := star_r u u
  have scale (c : ℂ) (hc : star c = c) (A : Space n →L[ℂ] Space n)
      (h : IsSelfAdjoint A) : IsSelfAdjoint (c • A) := by
    change star (c • A) = _
    rw [star_smul,hc, show star A = _ from h]
  have e1 : IsSelfAdjoint (1 : Space n →L[ℂ] Space n) := star_one _
  have ef : IsSelfAdjoint (F n).starProjection := star_F n
  have h := (((((rr (sb n false)).add (rr (sb n true))).add
    (scale n (by simp) _ (rr (e false w)))).add
    (scale n (by simp) _ (rr (e true w)))).sub
    (scale n (by simp) _ e1)).add (scale ((n:ℂ)-1) (by simp) _ ef)
  have hpair (A : Space n →L[ℂ] Space n) : IsSelfAdjoint (A + star A) := by
    change star (A + star A) = _
    exact (star_add A (star A)).trans
      ((congrArg (star A + ·) (star_star A)).trans (add_comm _ _))
  have g := h.add (hpair (r (sa n) (sb n false)))
  rw [star_r,← add_assoc] at g
  exact g

theorem selfAdjoint_K (w : Fin n) : IsSelfAdjoint (K w) := by
  simp only [IsSelfAdjoint, K, star_mul, star_C, show star (K0 w) = _ from selfAdjoint_K0 w, mul_assoc]

theorem selfAdjoint_H (w : Fin n) : IsSelfAdjoint (H w) := by
  simp only [IsSelfAdjoint, H, star_add, star_sub, star_smul, star_natCast,
    star_one, star_mul, star_D, star_F, star_star, show star (K w) = _ from selfAdjoint_K w, mul_assoc]
  abel

attribute [local instance] InnerProductSpace.complexToReal

theorem conservative {A : Space n →L[ℂ] Space n} (h : IsSelfAdjoint A) :
    Interaction.Conservative (Tails.generator A) := by
  intro z
  have hz := (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp h).im_inner_self_apply z
  change (inner ℂ z (A z)).im = 0 at hz
  rw [real_inner_eq_re_inner ℂ]
  change (inner ℂ z ((-Complex.I) • A z)).re = 0
  simp [inner_smul_right,Complex.mul_re,hz]

end Thread.Rays
