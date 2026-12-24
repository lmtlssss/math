import LoadBlock

/-! A single exterior test vector controls marked-only loading at every
time. The energy shift a and hopping g may be chosen independently. -/
noncomputable section
open Real
open scoped InnerProductSpace
namespace Thread.Load
open Tails
variable {G : Type} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    {H : G →L[ℂ] G} {u w h d : G} {a g m : ℝ}

omit [CompleteSpace G] in
/-- Shift the origin by a. The correction h/a cancels the direct entrance term. -/
theorem strong_column (ha : 0 < a)
    (hw : H w = (2 : ℂ) • w + (g : ℂ) • u + h)
    (hh : H h = (m : ℂ) • w + d - (a : ℂ) • h) :
    H (w + (a : ℂ)⁻¹ • h) = ((2 + m/a : ℝ) : ℂ) • w +
      ((g : ℂ) • u + (a : ℂ)⁻¹ • d) := by
  rw [map_add,map_smul,hw,hh,smul_sub,inv_smul_smul₀ (Complex.ofReal_ne_zero.mpr ha.ne')]
  push_cast
  rw [div_eq_mul_inv]
  module

/-- For the marked-only experiment, take a=n−2, g=√(n−1), h=Vw and d=Dh. -/
theorem strong_load (hH : IsSelfAdjoint H) (ha : 0 < a) (hg : 0 ≤ g) (hm : 0 ≤ m)
    (nu : ‖u‖ = 1) (nw : ‖w‖ = 1)
    (hu : H u = (g : ℂ) • w)
    (hw : H w = (2 : ℂ) • w + (g : ℂ) • u + h)
    (hh : H h = (m : ℂ) • w + d - (a : ℂ) • h) (t : ℝ) :
    (2 + m/a) * ‖⟪w,evolution H hH t u⟫_ℂ‖ ≤ 2*g + g*‖h‖/a + ‖d‖/a := by
  let q := w + (a : ℂ)⁻¹ • h
  let r := (g : ℂ) • u + (a : ℂ)⁻¹ • d
  let x := evolution H hH t u
  have nx : ‖x‖ = 1 := (LinearIsometryEquiv.norm_map _ _).trans nu
  have nhx : ‖H x‖ = g := by
    unfold x
    rw [flow_commutes, LinearIsometryEquiv.norm_map,hu,norm_smul,nw,mul_one,
      Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hg]
  have nq : ‖q‖ ≤ 1 + a⁻¹ * ‖h‖ := by
    apply (norm_add_le _ _).trans
    rw [nw,norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ha]
  have nr : ‖r‖ ≤ g + a⁻¹ * ‖d‖ := by
    apply (norm_add_le _ _).trans
    rw [norm_smul,norm_smul,nu,mul_one,norm_inv,Complex.norm_real,Complex.norm_real,
      Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos ha,abs_of_nonneg hg]
  have he : ((2 + m/a : ℝ) : ℂ) * ⟪w,x⟫_ℂ = ⟪q,H x⟫_ℂ - ⟪r,x⟫_ℂ := by
    have hc : H q = ((2 + m/a : ℝ) : ℂ) • w + r := strong_column ha hw hh
    rw [← ContinuousLinearMap.adjoint_inner_left,← ContinuousLinearMap.star_eq_adjoint,
      hH.star_eq,hc,inner_add_left,inner_smul_left,Complex.conj_ofReal,add_sub_cancel_right]
  have he' := congrArg norm he
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity :
    0 ≤ 2 + m/a)] at he'
  apply he'.trans_le
  apply (norm_sub_le _ _).trans
  apply (add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _)).trans
  rw [nx,nhx,mul_one]
  apply (add_le_add (mul_le_mul_of_nonneg_right nq hg) nr).trans_eq
  ring

theorem strong_launch (hH : IsSelfAdjoint H) (ha : 0 < a) (hg : 0 ≤ g) (hm : 0 ≤ m)
    (nu : ‖u‖ = 1) (nw : ‖w‖ = 1)
    (hu : H u = (g : ℂ) • w)
    (hw : H w = (2 : ℂ) • w + (g : ℂ) • u + h)
    (hh : H h = (m : ℂ) • w + d - (a : ℂ) • h) (s : G) (t : ℝ) :
    ‖⟪w,evolution H hH t s⟫_ℂ‖ ≤ ‖s-u‖ + (2*g + g*‖h‖/a + ‖d‖/a)/(2 + m/a) := by
  have hb := strong_load hH ha hg hm nu nw hu hw hh t
  have hs := norm_sub_norm_le ⟪w,evolution H hH t s⟫_ℂ ⟪w,evolution H hH t u⟫_ℂ
  rw [← inner_sub_right,← map_sub] at hs
  have hc := hs.trans (norm_inner_le_norm _ _)
  rw [LinearIsometryEquiv.norm_map,nw,one_mul] at hc
  apply (sub_le_iff_le_add.mp hc).trans
  exact add_le_add le_rfl ((le_div_iff₀ (by positivity)).mpr ((mul_comm _ _).trans_le hb))

/-- A direct bound in terms of the marked load m and an exterior norm bound B. -/
theorem strong_marked (hH : IsSelfAdjoint H) (ha : 0 < a) (hg : 0 ≤ g) (hm : 0 < m)
    (nu : ‖u‖ = 1) (nw : ‖w‖ = 1)
    (hu : H u = (g : ℂ) • w)
    (hw : H w = (2 : ℂ) • w + (g : ℂ) • u + h)
    (hh : H h = (m : ℂ) • w + d - (a : ℂ) • h)
    {B : ℝ} (nh : ‖h‖ = √m) (nd : ‖d‖ ≤ B * √m) (t : ℝ) :
    ‖⟪w,evolution H hH t u⟫_ℂ‖ ≤ 2*g*a/m + (g+B)/√m := by
  have hb := strong_load hH ha hg hm.le nu nw hu hw hh t
  rw [nh] at hb
  have hp : 0 < √m := by positivity
  apply (mul_le_mul_iff_right₀ (by positivity : 0 < m/a)).mp
  apply (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2))
    (norm_nonneg _)).trans
  apply hb.trans
  apply (add_le_add le_rfl (div_le_div_of_nonneg_right nd ha.le)).trans_eq
  field_simp
  linear_combination (g+B) * Real.sq_sqrt hm.le

/-- The actual normalized launch adds at most the initial marked amplitude. -/
theorem strong_start (hH : IsSelfAdjoint H) (ha : 0 < a) (hg : 0 ≤ g) (hm : 0 < m)
    (nu : ‖u‖ = 1) (nw : ‖w‖ = 1)
    (hu : H u = (g : ℂ) • w)
    (hw : H w = (2 : ℂ) • w + (g : ℂ) • u + h)
    (hh : H h = (m : ℂ) • w + d - (a : ℂ) • h)
    {B : ℝ} (nh : ‖h‖ = √m) (nd : ‖d‖ ≤ B * √m) (n : ℕ) (t : ℝ) :
    ‖⟪w,evolution H hH t (start n u w)⟫_ℂ‖ ≤ 2*g*a/m + (g+B)/√m + 1/√(n : ℝ) := by
  have hb := strong_marked hH ha hg hm nu nw hu hw hh nh nd t
  have hc : ‖⟪w,evolution H hH t w⟫_ℂ‖ ≤ 1 := by
    simpa [nw] using norm_inner_le_norm (𝕜 := ℂ) w (evolution H hH t w)
  have hl : TwoLevel.hopping n ≤ 1 := by
    unfold TwoLevel.hopping
    exact Real.sqrt_le_iff.mpr ⟨zero_le_one, by rw [one_pow]; exact sub_le_self _ (by positivity)⟩
  rw [start,map_add,map_smul,map_smul,inner_add_right,inner_smul_right,inner_smul_right]
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg (by unfold TwoLevel.hopping; positivity : 0 ≤ TwoLevel.hopping n),
    abs_of_nonneg (by positivity : 0 ≤ 1/√(n : ℝ))]
  exact add_le_add ((mul_le_of_le_one_left (norm_nonneg _) hl).trans hb)
    (mul_le_of_le_one_right (by positivity) hc)

end Thread.Load
