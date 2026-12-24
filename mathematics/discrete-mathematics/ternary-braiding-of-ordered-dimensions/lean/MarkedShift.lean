import SourceLaw
import ModeGap
/-! Change only the marked diagonal. The modified target includes the first
exterior vector divided by N-1. The bound is finite and needs no truncation. -/
noncomputable section
namespace Thread.Exposure
open Tails Complex
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {n : ℕ} {H : E →L[ℂ] E} {s w h d : E} {m : ℝ}

theorem compensation (hn : 2 ≤ n) (hH : IsSelfAdjoint H)
    (hs : H s = (↑(Real.sqrt ↑n) : ℂ) • w +
       (↑(Real.sqrt ↑n) : ℂ)⁻¹ • (h - (↑m / ((n : ℂ)-1)) • w))
    (hw : H w = (↑(Real.sqrt ↑n) : ℂ) • s + h - (↑m / ((n : ℂ)-1)) • w)
    (hh : H h = (m : ℂ) • w + d - ((n : ℂ)-1) • h)
    (nw : ‖w‖ = 1) (hm : 0 ≤ m) :
    ‖evolution H hH (searchTime n) s - (-I) • w‖ ≤
      (‖h‖+m) / ((n : ℝ)*((n : ℝ)-1)) +
      ‖d‖ / (Real.sqrt n * ((n : ℝ)-1)) + ‖h‖ / ((n : ℝ)-1) := by
  let k := Real.sqrt ↑n
  let a := (n : ℝ) - 1
  have ha : 0 < a := by unfold a; exact sub_pos.mpr (by exact_mod_cast (show 1 < n by omega))
  have hk : 0 < k := by unfold k; positivity
  have hsq : (k : ℂ)^2 = n := by
    exact_mod_cast (Real.sq_sqrt (by positivity : 0 ≤ (n : ℝ)))
  have ha' : (a : ℂ) = (n : ℂ)-1 := by simp [a]
  have ha0 : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have hk0 : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  let q := w + (a : ℂ)⁻¹ • h
  have hb : (k : ℂ)⁻¹ = k * (a : ℂ)⁻¹ - (k : ℂ)⁻¹ * (a : ℂ)⁻¹ := by
    field_simp
    linear_combination -hsq + ha'
  rw [← ha'] at hs hw hh
  have hx : H s = (k : ℂ) • q + (-(k : ℂ)⁻¹ * (a : ℂ)⁻¹) • (h + (m : ℂ) • w) := by
    rw [hs]
    change (k : ℂ) • w + (k : ℂ)⁻¹ • _ = _
    unfold q
    rw [smul_sub, ← mul_smul]
    nth_rw 1 [hb]
    module
  have hy : H q = (k : ℂ) • s + (a : ℂ)⁻¹ • d := by
    unfold q
    rw [map_add,map_smul,hw,hh,smul_sub,smul_smul, inv_mul_cancel₀ ha0,one_smul]
    change (k : ℂ) • s + _ - _ + _ = _
    simp only [div_eq_mul_inv]
    module
  have h1 := source_distance (by omega : 0 < n) hH hx hy
  have h2 := norm_add_le h ((m : ℂ) • w)
  rw [norm_smul, norm_real, Real.norm_eq_abs,abs_of_nonneg hm,nw,mul_one] at h2
  rw [norm_smul,norm_smul,norm_mul,norm_neg,norm_inv,norm_inv,norm_real,
    norm_real,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos ha,abs_of_pos hk] at h1
  have h3 := dist_triangle (evolution H hH (searchTime n) s) ((-I) • q) ((-I) • w)
  simp only [dist_eq_norm] at h3
  rw [← smul_sub, norm_smul, norm_neg, norm_I, one_mul, show q - w =
    (a : ℂ)⁻¹ • h by unfold q; abel, norm_smul,norm_inv,norm_real, Real.norm_eq_abs,
    abs_of_pos ha] at h3
  rw [show ‖h‖ / ((n : ℝ)-1) = a⁻¹ * ‖h‖ by rw [div_eq_inv_mul]]
  refine h3.trans ((add_le_add_left h1 _).trans ?_)
  apply add_le_add_left
  refine (div_le_div_of_nonneg_right (add_le_add_left
      (mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ k⁻¹ * a⁻¹)) _) hk.le).trans ?_
  have hk' : k^2 = (n : ℝ) := Real.sq_sqrt (by positivity)
  change (_ + _) / k ≤ (‖h‖+m) / ((n : ℝ) * a) + ‖d‖ / (k * a)
  rw [← hk']
  apply le_of_eq
  field_simp

end Thread.Exposure
