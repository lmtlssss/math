import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum

/-!
The two measurements of a return, the finite tail certificate, and
an error certificate for the high precision estimator. Angles in radians.
Logarithms are natural throughout this file. No physical oracle is assumed.
-/
noncomputable section
namespace Abilitesophi.Harmonic
open Finset Real

def power (t : ℝ) (m : ℕ) := sin (m*t) ^ 2

theorem two_readings (t : ℝ) (m : ℕ) (h : m ≠ 0) (ht : sin t ≠ 0) :
    sin t ^ 2 * (sin (m*t) / (m*sin t)) ^ 2 = power t m / m ^ 2 := by
  have hn : (m : ℝ) ≠ 0 := by exact_mod_cast h
  unfold power
  field_simp

theorem power_le_one (t : ℝ) (m : ℕ) : power t m ≤ 1 := by
  unfold power
  nlinarith [sin_sq_add_cos_sq (m*t), sq_nonneg (cos (m*t))]

theorem power_le_square (t : ℝ) (m : ℕ) : power t m ≤ m^2 * sin t ^ 2 := by
  have aux : ∀ n : ℕ, |sin (n*t)| ≤ (n:ℝ) * |sin t| := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ, add_mul, one_mul, sin_add]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, add_mul, one_mul]
      exact add_le_add ((mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)).trans ih)
        (mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one _))
  have hm := pow_le_pow_left₀ (abs_nonneg _) (aux m) 2
  rw [sq_abs, mul_pow, sq_abs] at hm
  exact hm

def weight (k : ℕ) : ℝ := 2 / (((k:ℝ)+1)*(k+2)*(k+3))
def rem (k : ℕ) : ℝ := 1 / (((k:ℝ)+1)*(k+2))

theorem telescope (k : ℕ) : weight k = rem k - rem (k+1) := by
  unfold weight rem
  push_cast
  rw [show (k:ℝ)+1+1=k+2 by ring, show (k:ℝ)+1+2=k+3 by ring]
  field_simp
  ring

theorem consecutive (k r : ℕ) :
    ∑ j ∈ range r, weight (k+j) = rem k - rem (k+r) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [sum_range_succ, ih, telescope (k+r), Nat.add_succ k r, Nat.succ_eq_add_one (k+r)]
    ring

def energy {n : ℕ} (t : Fin n → ℝ) (k : ℕ) :=
  weight k * ∑ i, power (t i) (k+2)

theorem band_bounds {n : ℕ} (t : Fin n → ℝ) (k : ℕ)
    (hp : ∑ i, sin (t i)^2 = 1) :
    0 ≤ energy t k ∧ energy t k ≤ weight k * min (n:ℝ) (((k:ℝ)+2)^2) := by
  have hw : 0 ≤ weight k := by unfold weight; positivity
  unfold energy
  constructor
  · unfold power
    exact mul_nonneg hw (sum_nonneg (fun i _ => sq_nonneg _))
  · apply mul_le_mul_of_nonneg_left _ hw
    apply le_min
    · simpa using sum_le_sum (s := (univ : Finset (Fin n)))
        (fun i _ => power_le_one (t i) (k+2))
    · have h := sum_le_sum (s := (univ : Finset (Fin n)))
        (fun i _ => power_le_square (t i) (k+2))
      rw [← mul_sum, hp, mul_one] at h
      push_cast at h
      exact h

theorem tail_bound {n : ℕ} (t : Fin n → ℝ) (k r : ℕ) :
    ∑ j ∈ range r, energy t (k+j) ≤ n * rem k := by
  calc
    _ ≤ ∑ j ∈ range r, weight (k+j) * (n:ℝ) := by
      apply sum_le_sum
      intro j _
      apply mul_le_mul_of_nonneg_left _ (by unfold weight; positivity)
      simpa using sum_le_sum (s := (univ : Finset (Fin n)))
        (fun i _ => power_le_one (t i) (k+j+2))
    _ = (rem k - rem (k+r)) * n := by rw [← sum_mul, consecutive]
    _ ≤ _ := by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (sub_le_self _ (by unfold rem; positivity)) (by positivity)

theorem crossing (B N : ℝ) (hb : 0 < B) (hn : 0 ≤ N) :
    B * min 1 (N / B^2) ≤ Real.sqrt N := by
  rcases le_total B (Real.sqrt N) with h | h
  · exact (mul_le_of_le_one_right hb.le (min_le_left _ _)).trans h
  · have hs := Real.sq_sqrt hn
    apply le_trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hb.le)
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg N)]

theorem cross_bound {n : ℕ} (p r : Fin n → ℝ) (δ : ℝ)
    (hp : ∀ i, 0 ≤ p i) (hr : ∀ i, 0 < r i)
    (hn : ∑ i, p i = 1) (hs : 0 < ∑ i, r i)
    (hd : ∀ i, (p i - r i)^2 ≤ 16*δ^2*r i) :
    (∑ i, p i * log (p i / (r i / ∑ j, r j))) ≤ n * (16*δ^2) := by
  have loc (i : Fin n) :
      p i * log (p i / r i) ≤ 16*δ^2 + p i - r i := by
    rcases (hp i).eq_or_lt with h | h
    · have hi := hd i
      rw [← h] at hi ⊢
      simp
      nlinarith [hr i]
    · apply le_trans (mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos h (hr i))) h.le)
      have := hr i
      field_simp
      nlinarith [hd i]
  have split (i : Fin n) :
      p i * log (p i / (r i / ∑ j, r j)) =
      p i * log (p i / r i) + p i * log (∑ j, r j) := by
    rcases (hp i).eq_or_lt with h | h
    · simp [← h]
    · rw [div_div_eq_mul_div, mul_div_right_comm, log_mul (div_pos h (hr i)).ne' hs.ne', mul_add]
  simp_rw [split]
  rw [sum_add_distrib, ← sum_mul, hn, one_mul]
  have hl := sum_le_sum (s := (univ : Finset (Fin n))) (fun i _ => loc i)
  rw [sum_sub_distrib, sum_add_distrib, hn, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hl
  linarith [log_le_sub_one_of_pos hs]
end Abilitesophi.Harmonic
