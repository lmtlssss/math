import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum

/-!
# Scalar part of the query certificate

The integral for one side of the preparation witness is exact. The final
sandwich uses separate hypotheses for the query upper bound from state
conversion, and for the independent lower bounds. The quantum algorithms
and the adversary theorem are not axioms or claimed formalizations here.
-/

noncomputable section
namespace Abilitesophi.Gram
open Real MeasureTheory

theorem split (f g : ℂ) :
    1 - f = (1 - g) + g * (1 - f) + f * (g - 1) := by ring

theorem half_log (n : ℝ) (hn : 2 ≤ n) : 1/2 ≤ log n := by
  have h := Real.one_sub_inv_le_log_of_pos (show (0:ℝ) < 2 by norm_num)
  exact le_trans (by norm_num at h; exact h) (Real.log_le_log (by norm_num : (0:ℝ) < 2) hn)

theorem moment_scale (n : ℝ) (hn : 2 ≤ n) :
    2 * (1 + log n)^2 + 8 ≤ (8 * log n)^2 := by
  have h := half_log n hn
  nlinarith [sq_nonneg (log n - 1/2)]

theorem gram_integral (t d : ℝ) :
    (∫ r in (0:ℝ)..t, (d/2) * exp ((-(d/2))*r)) =
      1 - exp ((-(d/2))*t) := by
  by_cases h : d = 0
  · simp [h]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_left exp (show -(d/2) ≠ 0 from neg_ne_zero.mpr (div_ne_zero h (by norm_num))),
    integral_exp, mul_zero, Real.exp_zero, smul_eq_mul]
  field_simp
  ring

theorem phase_integral (t : ℝ) (z : ℂ) :
    (∫ r in (0:ℝ)..t, (-z) * Complex.exp (z*r)) =
      1 - Complex.exp (z*t) := by
  by_cases h : z = 0
  · simp [h]
  rw [intervalIntegral.integral_const_mul, integral_exp_mul_complex h]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  field_simp
  ring

def radial (n r : ℝ) : ℝ := √(4*n/(3*r))

theorem prepare (n t : ℝ) (hn : 0 ≤ n) (ht : 0 ≤ t) :
    (∫ r in (0:ℝ)..t, radial n r) = 2 * √(4*n/3) * √t := by
  have eq : ∀ r : ℝ, 0 ≤ r → radial n r = √(4*n/3) * r ^ (-(1/2:ℝ)) := by
    intro r hr
    unfold radial
    rw [show 4*n/(3*r) = 4*n/3/r by ring, Real.sqrt_div (by positivity), Real.rpow_neg hr,
      ← Real.sqrt_eq_rpow, div_eq_mul_inv]
  rw [intervalIntegral.integral_congr (g := fun r => √(4*n/3) * r ^ (-(1/2:ℝ)))
    (fun r hr => eq r (by rw [Set.uIcc_of_le ht] at hr; exact hr.1)),
    intervalIntegral.integral_const_mul, integral_rpow (h := Or.inl (by norm_num)),
    show -(1/2:ℝ)+1 = 1/2 by norm_num,
    Real.zero_rpow (by norm_num), ← Real.sqrt_eq_rpow]
  ring

theorem upper_envelope (n t l : ℝ) (hn : 2 ≤ n) (ht : 0 < t)
    (hl : l^2 ≤ 2 * (1 + log n)^2 + 8) :
    4 * (∫ r in (0:ℝ)..t, radial n r) + 2*t*√(l^2 + n/t)
       ≤ 18 * √(n*t) + 16 * t * log n := by
  have hn₀ : 0 ≤ n := by linarith
  have hlog : 0 ≤ log n := by linarith [half_log n hn]
  have hr : √(4*n/3) ≤ 2*√n := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt hn₀]
    linarith
  have hs : √(l^2 + n/t) ≤ 8*log n + √(n/t) := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    rw [add_sq, Real.sq_sqrt (by positivity)]
    have hpos : 0 ≤ 2 * (8*log n) * √(n/t) := by positivity
    linarith [moment_scale n hn]
  have htq : t*√(n/t) = √(n*t) := by
    calc
      t*√(n/t) = √(t^2)*√(n/t) := by rw [Real.sqrt_sq ht.le]
      _ = √(t^2*(n/t)) := (Real.sqrt_mul (sq_nonneg t) _).symm
      _ = √(n*t) := by congr 1; field_simp
  rw [prepare n t hn₀ ht.le]
  have h1 := mul_le_mul_of_nonneg_right hr (Real.sqrt_nonneg t)
  have h2 := mul_le_mul_of_nonneg_left hs ht.le
  rw [mul_add, htq] at h2
  rw [Real.sqrt_mul hn₀]
  rw [Real.sqrt_mul hn₀] at h2
  linarith

/-- The quantum estimates are hypotheses. Here c controls the interrogation
time, B the cost of state conversion, and a the smaller lower-bound constant. -/
theorem sandwich (n e t l q a B c : ℝ)
    (hn : 2 ≤ n) (he : 0 < e) (ht : 0 < t) (hc : 1 ≤ c)
    (ha : 0 < a) (hB : 0 < B) (htc : t ≤ c/e)
    (hl : l^2 ≤ 2 * (1 + log n)^2 + 8)
    (hprep : q ≤ B * (4 * (∫ r in (0:ℝ)..t, radial n r) + 2*t*√(l^2 + n/t)))
    (hs : a * √(n/e) ≤ q) (hp : a * (log n/e) ≤ q) :
    a/2 * (√(n/e) + log n/e) ≤ q ∧
    q ≤ (18*B*c) * (√(n/e) + log n/e) := by
  have _ := ha
  constructor
  · linarith
  have hn₀ : 0 ≤ n := by linarith
  have hc₀ : 0 ≤ c := by linarith
  have hlog : 0 ≤ log n := by linarith [half_log n hn]
  have htq : √(n*t) ≤ c*√(n/e) := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    calc
      n*t ≤ n*(c/e) := mul_le_mul_of_nonneg_left htc hn₀
      _ = c*(n/e) := by ring
      _ ≤ c^2*(n/e) := mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
  have hlogq : t * log n ≤ c * (log n/e) := by
    calc
      t * log n ≤ c/e * log n := mul_le_mul_of_nonneg_right htc hlog
      _ = c * (log n/e) := by ring
  refine hprep.trans ?_
  rw [show (18*B*c) * (√(n/e) + log n/e) = B*((18*c) * (√(n/e) + log n/e)) by ring]
  apply mul_le_mul_of_nonneg_left _ hB.le
  refine (upper_envelope n t l hn ht hl).trans ?_
  have hpos : 0 ≤ c*(log n/e) := by positivity
  linarith

end Abilitesophi.Gram
