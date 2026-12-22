import Born
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

noncomputable section
namespace Abilitesophi
open Relative Real

def price (n : ℕ) (ε : ℝ) := √((n:ℝ)/ε) + log n / log 2 / ε

theorem budget {n m : ℕ} (hn : 2 ≤ (n:ℝ)) {ε : ℝ} (he : 0 < ε) (hs : ε ≤ 1/32)
    (h : 2*π*m/(4*log n) ≤ 88*π/(ε*log 2)) :
    limit n (2*π*m/(4*log n)) ≤ 60000000 * price n ε := by
  have h₂ := Gram.half_log 2 le_rfl
  have hp : 0 < log 2 := by linarith
  have hu : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have hn₂ := Gram.half_log n hn
  let t := 2*π*m/(4*log n)
  have ht : t ≤ 704/ε := by
    apply h.trans
    rw [div_le_div_iff₀ (by positivity) he]
    nlinarith [mul_le_mul_of_nonneg_right pi_le_four he.le]
  have hs₁ : √(n*t) ≤ 27 * √((n:ℝ)/ε) := by
    apply Real.sqrt_le_iff.mpr
    constructor
    · positivity
    rw [mul_pow,sq_sqrt (by positivity)]
    have hk := mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ (n:ℝ))
    have eq : (n:ℝ)*(704/ε) = 704*((n:ℝ)/ε) := by ring
    rw [eq] at hk
    linarith [show 0 ≤ (n:ℝ)/ε by positivity]
  have l : log n ≤ log n / log 2 :=
    (le_div_iff₀ hp).mpr (mul_le_of_le_one_right (by linarith) hu)
  have hl : t*log n ≤ 704 * (log n / log 2 / ε) := by
    apply (mul_le_mul_of_nonneg_right ht (by linarith : 0 ≤ log n)).trans
    rw [div_mul_eq_mul_div,mul_div_assoc]
    gcongr
  have hs₂ : 1 ≤ log n / log 2 / ε := (le_div_iff₀ he).mpr (by linarith)
  unfold price limit
  change 5000 * (18 * √(n*t) + 16*t*log n + 3) + 2 ≤ _
  linarith [Real.sqrt_nonneg ((n:ℝ)/ε)]
end Abilitesophi
