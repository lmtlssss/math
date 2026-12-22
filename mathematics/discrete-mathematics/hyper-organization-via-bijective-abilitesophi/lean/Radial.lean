import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

noncomputable section
namespace Radial
open MeasureTheory Set Real Filter Topology

variable {a b : ℝ}

private theorem integral_power (ha : 0 < a) (n : ℕ) (hn : 0 < n) :
    IntegrableOn (fun s : ℝ => 1 / (a+s)^(n+1)) (Ioi 0) ∧
    (∫ s in Ioi (0 : ℝ), 1 / (a+s)^(n+1)) = 1 / ((n:ℝ) * a^n) := by
  let F : ℝ → ℝ := fun s => -1 / ((n:ℝ) * (a+s)^n)
  let f : ℝ → ℝ := fun s => 1 / (a+s)^(n+1)
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hd : ∀ s ∈ Ici (0 : ℝ), HasDerivAt F (f s) s := by
    intro s hs
    have h : 0 < a+s := add_pos_of_pos_of_nonneg ha hs
    have hp := (((hasDerivAt_id' s).const_add a).pow n).const_mul (n:ℝ)
    have hp0 : (n:ℝ) * (a+s)^n ≠ 0 := by positivity
    apply ((hasDerivAt_const s (-1 : ℝ)).div hp hp0).congr_deriv
    unfold f
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    simp only [Pi.pow_apply, Nat.succ_eq_add_one, Nat.add_sub_cancel, pow_succ]
    have : (↑(k+1) : ℝ) ≠ 0 := hn'.ne'
    field_simp
    ring
  have hp : ∀ s ∈ Ioi (0 : ℝ), 0 ≤ f s := by
    intro s hs
    have : 0 < s := hs
    unfold f
    positivity
  have ht : Tendsto F atTop (𝓝 0) := by
    have h : Tendsto (fun s : ℝ => a + s) atTop atTop := tendsto_atTop_mono (fun s => le_add_of_nonneg_left ha.le) tendsto_id
    exact tendsto_const_nhds.div_atTop (((tendsto_pow_atTop hn.ne').comp h).const_mul_atTop hn')
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' hd hp ht, ?_⟩
  have h := integral_Ioi_of_hasDerivAt_of_nonneg' hd hp ht
  simpa only [F, f, add_zero, zero_sub, neg_div, neg_neg] using h

theorem integral_sq (ha : 0 < a) :
    (∫ s in Ioi (0 : ℝ), 1 / (a+s)^2) = 1 / a := by
  simpa using (integral_power ha 1 (by decide)).2

theorem integral_cube (ha : 0 < a) :
    (∫ s in Ioi (0 : ℝ), 1 / (a+s)^3) = 1 / (2 * a^2) := by
  simpa using (integral_power ha 2 (by decide)).2

theorem integral_four (ha : 0 < a) :
    (∫ s in Ioi (0 : ℝ), 1 / (a+s)^4) = 1 / (3 * a^3) := by
  simpa using (integral_power ha 3 (by decide)).2

private theorem cross (ha : 0 < a) (hb : 0 < b) (hne : a ≠ b) :
    IntegrableOn (fun s : ℝ => 1 / ((a+s)*(b+s))) (Ioi 0) ∧
    (∫ s in Ioi (0 : ℝ), 1 / ((a+s)*(b+s))) = (Real.log a - Real.log b)/(a-b) := by
  let F : ℝ → ℝ := fun s => Real.log ((b+s)/(a+s)) / (a-b)
  let f : ℝ → ℝ := fun s => 1 / ((a+s)*(b+s))
  have hd : ∀ s ∈ Ici (0 : ℝ), HasDerivAt F (f s) s := by
    intro s hs
    have ha' : 0 < a+s := add_pos_of_pos_of_nonneg ha hs
    have hb' : 0 < b+s := add_pos_of_pos_of_nonneg hb hs
    have hratio : (b+s)/(a+s) ≠ 0 := by positivity
    have hab := sub_ne_zero.mpr hne
    have h := ((hasDerivAt_id' s).const_add b).div ((hasDerivAt_id' s).const_add a) ha'.ne'
    apply ((h.log hratio).div_const (a-b)).congr_deriv
    unfold f
    simp only [Pi.div_apply]
    field_simp
    ring
  have hp : ∀ s ∈ Ioi (0 : ℝ), 0 ≤ f s := by
    intro s hs
    have : 0 < s := hs
    unfold f
    positivity
  have ht : Tendsto F atTop (𝓝 0) := by
    have h : Tendsto (fun s : ℝ => a + s) atTop atTop :=
      tendsto_atTop_mono (fun s => le_add_of_nonneg_left ha.le) tendsto_id
    have hr : Tendsto (fun s : ℝ => (b+s)/(a+s)) atTop (𝓝 1) := by
      have h' := (h.const_div_atTop (b-a)).const_add 1
      rw [add_zero] at h'
      apply h'.congr'
      filter_upwards [eventually_gt_atTop (0:ℝ)] with s hs
      have : a+s ≠ 0 := by positivity
      field_simp
      ring
    simpa [F] using (hr.log one_ne_zero).div_const (a-b)
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' hd hp ht, ?_⟩
  have h := integral_Ioi_of_hasDerivAt_of_nonneg' hd hp ht
  simpa [F, f, Real.log_div hb.ne' ha.ne', ← neg_div, neg_sub] using h

theorem integral_cross (ha : 0 < a) (hb : 0 < b) (hne : a ≠ b) :
    (∫ s in Ioi (0 : ℝ), 1 / ((a+s)*(b+s))) = (Real.log a - Real.log b)/(a-b) :=
  (cross ha hb hne).2


/-- Three real representatives in the radial coordinate. -/
def u (x s : ℝ) := x / (x^2+s)
def v (x s : ℝ) := -2*x^3 / (x^2+s)^2
def phi (x s : ℝ) := x^2 / (x^2+s)

variable {x y : ℝ}

theorem u_norm_sq (hx : 0 < x) :
    (∫ s in Ioi (0 : ℝ), (u x s)^2) = 1 := by
  have h : 0 < x^2 := by positivity
  have e : (fun s => (u x s)^2) = fun s => x^2 * (1/(x^2+s)^2) := by
    funext s
    unfold u
    rw [div_pow, mul_one_div]
  rw [e, integral_const_mul, integral_sq h]
  field_simp

theorem v_norm_sq (hx : 0 < x) :
    (∫ s in Ioi (0 : ℝ), (v x s)^2) = 4/3 := by
  have h : 0 < x^2 := by positivity
  have e : (fun s => (v x s)^2) = fun s => (-2*x^3)^2 * (1/(x^2+s)^4) := by
    funext s
    unfold v
    rw [div_pow, ← pow_mul, mul_one_div]
  rw [e, integral_const_mul, integral_four h]
  field_simp
  ring

theorem phi_norm_sq (hx : 0 ≤ x) :
    (∫ s in Ioi (0 : ℝ), (phi x s)^2) = x^2 := by
  rcases hx.eq_or_lt with h | h
  · subst x
    simp [phi]
  have e : (fun s => (phi x s)^2) = fun s => (x^2)^2 * (1/(x^2+s)^2) := by
    funext s
    unfold phi
    rw [div_pow, mul_one_div]
  rw [e, integral_const_mul, integral_sq (by positivity)]
  field_simp

theorem u_pair (hx : 0 < x) (hy : 0 < y) (hne : x^2 ≠ y^2) :
    (∫ s in Ioi (0 : ℝ), u x s * phi y s) =
      x*y^2 * ((Real.log (x^2) - Real.log (y^2))/(x^2-y^2)) := by
  have e : (fun s => u x s * phi y s) =
      fun s => x*y^2 * (1/((x^2+s)*(y^2+s))) := by
    funext s
    unfold u phi
    rw [div_mul_div_comm, mul_one_div]
  rw [e, integral_const_mul, integral_cross (by positivity) (by positivity) hne]

theorem phi_pair (hx : 0 < x) (hy : 0 < y) (hne : x^2 ≠ y^2) :
    (∫ s in Ioi (0 : ℝ), phi x s * phi y s) =
      x^2*y^2 * ((Real.log (x^2) - Real.log (y^2))/(x^2-y^2)) := by
  have e : (fun s => phi x s * phi y s) =
      fun s => x^2*y^2 * (1/((x^2+s)*(y^2+s))) := by
    funext s
    unfold phi
    rw [div_mul_div_comm, mul_one_div]
  rw [e, integral_const_mul, integral_cross (by positivity) (by positivity) hne]

theorem v_diag (hx : 0 < x) :
    (∫ s in Ioi (0 : ℝ), v x s * phi x s) = -x := by
  have e : (fun s => v x s * phi x s) =
      fun s => (-2*x^3*x^2) * (1/(x^2+s)^3) := by
    funext s
    unfold v phi
    rw [div_mul_div_comm, mul_one_div, pow_succ (x^2+s) 2]
  rw [e, integral_const_mul, integral_cube (by positivity)]
  field_simp

theorem v_pair (hx : 0 < x) (hy : 0 < y) (hne : x^2 ≠ y^2) :
    (∫ s in Ioi (0 : ℝ), v x s * phi y s) =
      (-2*x^3*y^2/(x^2-y^2)) *
        ((Real.log (x^2) - Real.log (y^2))/(x^2-y^2) - 1/x^2) := by
  have h₁ := (cross (a:=x^2) (b:=y^2) (by positivity) (by positivity) hne).1
  have h₂ : IntegrableOn (fun s : ℝ => 1/(x^2+s)^2) (Ioi 0) :=
    (integral_power (a:=x^2) (by positivity) 1 (by decide)).1
  calc
    _ = ∫ s in Ioi (0 : ℝ), (-2*x^3*y^2/(x^2-y^2)) *
          (1/((x^2+s)*(y^2+s)) - 1/(x^2+s)^2) := by
        refine setIntegral_congr_fun measurableSet_Ioi ?_
        intro s hs
        have hs' : 0 < s := hs
        have hne' := sub_ne_zero.mpr hne
        have ha : x^2+s ≠ 0 := by positivity
        have hb : y^2+s ≠ 0 := by positivity
        unfold v phi
        field_simp
        ring
    _ = _ := by
        rw [integral_const_mul, integral_sub h₁ h₂,
            integral_cross (by positivity) (by positivity) hne, integral_sq (by positivity)]

theorem u_diag (hx : 0 < x) :
    (∫ s in Ioi (0 : ℝ), u x s * phi x s) = x := by
  have e : (fun s => u x s * phi x s) =
      fun s => (x*x^2) * (1/(x^2+s)^2) := by
    funext s
    unfold u phi
    rw [div_mul_div_comm, mul_one_div, sq (x^2+s)]
  rw [e, integral_const_mul, integral_sq (by positivity)]
  field_simp

/-- The first witness uses the squared distance between the two radial labels. -/
theorem setup_integral (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (x^2-y^2) * (x + ∫ s in Ioi (0 : ℝ), v x s * phi y s) =
      x * (x^2 + y^2 - 2 * ∫ s in Ioi (0 : ℝ), phi x s * phi y s) := by
  rcases hx.eq_or_lt with h | hx'
  · subst x
    simp [v]
  rcases hy.eq_or_lt with h | hy'
  · subst y
    simp [phi, mul_comm]
  by_cases he : x^2 = y^2
  · have hxy : x = y := by nlinarith
    subst y
    simp only [sub_self, zero_mul, ← sq, phi_norm_sq hx]
    ring
  rw [v_pair hx' hy' he, phi_pair hx' hy' he]
  have := sub_ne_zero.mpr he
  field_simp
  ring

/-- The second witness gives a difference of two entropy summands. -/
theorem entropy_integral (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (x^2-y^2) * (x * Real.log (x^2) + ∫ s in Ioi (0 : ℝ), u x s * phi y s) =
      x * (x^2 * Real.log (x^2) - y^2 * Real.log (y^2)) := by
  rcases hx.eq_or_lt with h | hx'
  · subst x
    simp [u]
  rcases hy.eq_or_lt with h | hy'
  · subst y
    simp [phi]
    ring
  by_cases he : x^2 = y^2
  · rw [he, sub_self, zero_mul, sub_self, mul_zero]
  rw [u_pair hx' hy' he]
  have := sub_ne_zero.mpr he
  field_simp
  ring

/-- The measure on the open positive ray. -/
def ray : Measure ℝ := volume.restrict (Ioi 0)

theorem u_mem (hx : 0 ≤ x) : MemLp (u x) 2 ray := by
  have hm : Measurable (u x) := measurable_const.div (measurable_const.add measurable_id)
  rw [memLp_two_iff_integrable_sq hm.aestronglyMeasurable]
  rcases hx.eq_or_lt with h | h
  · subst x
    simp [u]
  by_contra hn
  have he := integral_undef hn
  change (∫ s in Ioi (0 : ℝ), (u x s)^2) = 0 at he
  rw [u_norm_sq h] at he
  norm_num at he

theorem v_mem (hx : 0 ≤ x) : MemLp (v x) 2 ray := by
  have hm : Measurable (v x) :=
    measurable_const.div ((measurable_const.add measurable_id).pow_const (2:ℕ))
  rw [memLp_two_iff_integrable_sq hm.aestronglyMeasurable]
  rcases hx.eq_or_lt with h | h
  · subst x
    simp [v]
  by_contra hn
  have he := integral_undef hn
  change (∫ s in Ioi (0 : ℝ), (v x s)^2) = 0 at he
  rw [v_norm_sq h] at he
  norm_num at he

theorem phi_mem (hx : 0 ≤ x) : MemLp (phi x) 2 ray := by
  have hm : Measurable (phi x) := measurable_const.div (measurable_const.add measurable_id)
  rw [memLp_two_iff_integrable_sq hm.aestronglyMeasurable]
  rcases hx.eq_or_lt with h | h
  · subst x
    simp [phi]
  by_contra hn
  have he := integral_undef hn
  change (∫ s in Ioi (0 : ℝ), (phi x s)^2) = 0 at he
  rw [phi_norm_sq h.le] at he
  exact (ne_of_gt (show 0 < x^2 by positivity)) he

open scoped RealInnerProductSpace

def U (hx : 0 ≤ x) : Lp ℝ 2 ray := (u_mem hx).toLp _
def V (hx : 0 ≤ x) : Lp ℝ 2 ray := (v_mem hx).toLp _
def Phi (hx : 0 ≤ x) : Lp ℝ 2 ray := (phi_mem hx).toLp _

private theorem pair_integral {f g : ℝ → ℝ} (hf : MemLp f 2 ray) (hg : MemLp g 2 ray) :
    ⟪hf.toLp f, hg.toLp g⟫ = ∫ s in Ioi (0 : ℝ), f s * g s := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with s hs ht
  rw [hs, ht]
  simp [mul_comm]

theorem norm_U (hx : 0 < x) : ‖U hx.le‖^2 = 1 := by
  rw [← real_inner_self_eq_norm_sq, U, pair_integral]
  simpa only [sq] using u_norm_sq hx

theorem norm_V (hx : 0 < x) : ‖V hx.le‖^2 = 4/3 := by
  rw [← real_inner_self_eq_norm_sq, V, pair_integral]
  simpa only [sq] using v_norm_sq hx

theorem norm_Phi (hx : 0 ≤ x) : ‖Phi hx‖^2 = x^2 := by
  rw [← real_inner_self_eq_norm_sq, Phi, pair_integral]
  simpa only [sq] using phi_norm_sq hx

theorem setup_witness (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (x^2-y^2) * ⟪V hx, Phi hy - Phi hx⟫ = x * ‖Phi hx - Phi hy‖^2 := by
  rw [norm_sub_sq_real, norm_Phi, norm_Phi, inner_sub_right, V, Phi, Phi,
      pair_integral, pair_integral, pair_integral]
  rcases hx.eq_or_lt with e | h
  · subst x
    simp [v]
  rw [v_diag h, sub_neg_eq_add]
  linarith [setup_integral hx hy]

theorem entropy_witness (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (x^2-y^2) * (x*(1+Real.log (x^2)) + ⟪U hx, Phi hy - Phi hx⟫) =
      x * (x^2 * Real.log (x^2) - y^2 * Real.log (y^2)) := by
  rw [inner_sub_right, U, Phi, Phi, pair_integral, pair_integral]
  rcases hx.eq_or_lt with e | h
  · subst x
    simp [u]
  rw [u_diag h]
  linarith [entropy_integral hx hy]

/-- The radial divided difference at its diagonal has the continuous value zero. -/
theorem setup_quotient (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ⟪V hx, Phi hy - Phi hx⟫ =
      x * (if x^2 = y^2 then 0 else ‖Phi hx - Phi hy‖^2/(x^2-y^2)) := by
  split
  · rename_i h
    have e : x = y := by nlinarith
    subst y
    simp
  · rename_i h
    rw [← mul_div_assoc, eq_div_iff (sub_ne_zero.mpr h), mul_comm]
    exact setup_witness hx hy

/-- Entropy derivative on the diagonal. A zero norm removes that coordinate. -/
theorem entropy_quotient (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x*(1 + Real.log (x^2)) + ⟪U hx, Phi hy - Phi hx⟫ =
      x * (if x^2 = y^2 then 1 + Real.log (x^2)
        else (x^2*Real.log (x^2)-y^2*Real.log (y^2))/(x^2-y^2)) := by
  split
  · rename_i h
    have e : x = y := by nlinarith
    subst y
    simp
  · rename_i h
    rw [← mul_div_assoc, eq_div_iff (sub_ne_zero.mpr h), mul_comm]
    exact entropy_witness hx hy
end Radial
