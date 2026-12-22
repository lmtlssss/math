import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Coefficients for the two successive Gram differences. The variables a,b
are probabilities. The definitions at zero never take a unit direction
of a zero vector. A mixed inner product is multiplied by its label norm.
-/
noncomputable section
namespace Abilitesophi.Witness
open Real Finset

def J (a b : ℝ) : ℝ :=
  if a = 0 ∨ b = 0 then 0 else if a = b then 1/a else (log a - log b)/(a-b)

def overlap (a b : ℝ) := a*b*J a b
def gap (a b : ℝ) := a + b - 2 * overlap a b
def B (a b : ℝ) := if a = b then 0 else gap a b / (a-b)
def L (a b : ℝ) := if a = b then 1 + log a else (a*log a - b*log b)/(a-b)

theorem J_symm (a b : ℝ) : J a b = J b a := by
  by_cases ha : a = 0
  · simp [J, ha]
  by_cases hb : b = 0
  · simp [J, hb]
  by_cases hab : a = b
  · subst b; rfl
  simp only [J, ha, hb, hab, Ne.symm hab, or_self, ite_false]
  rw [← neg_sub a b, ← neg_sub (log a) (log b), neg_div_neg_eq]

theorem gap_symm (a b : ℝ) : gap a b = gap b a := by
  unfold gap overlap
  rw [J_symm a b]
  ring

theorem gap_diag (a : ℝ) : gap a a = 0 := by
  by_cases ha : a = 0
  · simp [gap, overlap, ha]
  simp [gap, overlap, J, ha]
  field_simp
  ring

theorem B_identity (a b : ℝ) : (a-b)*B a b = gap a b := by
  by_cases h : a = b
  · subst b; simp [gap_diag]
  rw [B, ite_eq_right h, mul_div_cancel₀ _ (sub_ne_zero.mpr h)]

theorem L_identity (a b : ℝ) : (a-b)*L a b = a*log a - b*log b := by
  by_cases h : a = b
  · subst b; simp
  rw [L, ite_eq_right h, mul_div_cancel₀ _ (sub_ne_zero.mpr h)]

theorem B_antisymm (a b : ℝ) : B a b = -B b a := by
  by_cases h : a = b
  · subst b; simp [B]
  rw [B, B, ite_eq_right h, ite_eq_right (Ne.symm h), gap_symm a b, ← neg_sub a b, div_neg, neg_neg]

theorem L_symm (a b : ℝ) : L a b = L b a := by
  by_cases h : a = b
  · subst b; rfl
  rw [L, L, ite_eq_right h, ite_eq_right (Ne.symm h), ← neg_sub a b,
    ← neg_sub (a*log a) (b*log b), neg_div_neg_eq]

/-- Coefficient of the column witness, for entropy. -/
theorem entropy_coeff (a b : ℝ) (ha : a ≠ 0) :
    L a b = log a + b * J a b := by
  by_cases h : a = b
  · subst b; simp [L, J, ha, add_comm]
  by_cases hb : b = 0
  · subst b; simp [L, ha]
  simp only [L, J, ha, hb, or_self, h, ite_false]
  have := sub_ne_zero.mpr h
  field_simp
  ring

/-- The derivative overlap with v, divided by the label norm. -/
def V (a b : ℝ) :=
  if a = 0 ∨ b = 0 then 0 else if a = b then -1 else
    -2*a*b * ((J a b - 1/a)/(a-b))

theorem setup_coeff (a b : ℝ) (ha : a ≠ 0) :
    B a b = 1 + V a b := by
  by_cases h : a = b
  · subst b; simp [B, V, ha]
  by_cases hb : b = 0
  · subst b; simp [B, gap, overlap, V, ha]
  simp only [V, B, ha, hb, or_self, h, ite_false, gap, overlap]
  have := sub_ne_zero.mpr h
  field_simp
  ring

/-- The conjugate-row and column pieces use the SAME complex cross term. -/
theorem complex_filter (a b c : ℝ) (z : ℂ) :
    (a-z) * (c:ℂ) + (z-b) * (c:ℂ) = (((a-b)*c : ℝ) : ℂ) := by
  push_cast
  ring

theorem setup_filter (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) (z : ℂ) :
    (a-z) * ((1+V a b : ℝ) : ℂ) - (z-b)*((1+V b a : ℝ) : ℂ) = (gap a b : ℂ) := by
  rw [← setup_coeff _ _ ha, ← setup_coeff _ _ hb, B_antisymm b a, Complex.ofReal_neg,
    mul_neg, sub_neg_eq_add, complex_filter, B_identity]

theorem entropy_filter (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) (z : ℂ) :
    (a-z) * ((log a + b*J a b : ℝ) : ℂ) + (z-b)*((log b + a*J b a : ℝ) : ℂ) =
      ((a*log a-b*log b : ℝ) : ℂ) := by
  rw [← entropy_coeff _ _ ha, ← entropy_coeff _ _ hb, L_symm b a, complex_filter, L_identity]

theorem small_log {w : ℝ} (hw : 0 < w) (hw' : w ≤ 1) : w * (log w)^2 ≤ 4 := by
  have hs := sqrt_pos.mpr hw
  have h := log_le_sub_one_of_pos (inv_pos.mpr hs)
  rw [log_inv, log_sqrt hw.le] at h
  have aux : -(log w) ≤ 2 / √w := by rw [div_eq_mul_inv]; linarith
  have hneg := log_nonpos hw.le hw'
  have hk := pow_le_pow_left₀ (neg_nonneg.mpr hneg) aux 2
  rw [neg_sq, div_pow, sq_sqrt hw.le, le_div_iff₀ hw] at hk
  nlinarith

theorem log_budget {n : ℕ} (hn : 1 ≤ (n:ℝ)) (a : ℝ) (ha : 0 ≤ a) (hb : a ≤ 1) :
    a * (1 + log a)^2 ≤ 2*a*(1+log n)^2 + 8/n := by
  have np : (0:ℝ) < n := by linarith
  rcases ha.eq_or_lt with he | he
  · rw [← he]
    simp
    positivity
  have hl := log_nonneg hn
  have hu := log_nonpos ha hb
  rcases le_total (n*a) 1 with h | h
  · have hs := small_log (mul_pos np he) h
    rw [log_mul np.ne' he.ne', mul_assoc, ← le_div_iff₀' np] at hs
    have hz := mul_nonneg ha (sq_nonneg (1 - log n - (log n + log a)))
    rw [show (8:ℝ)/n = 2 * (4/n) by ring]
    linarith [mul_nonneg ha hl]
  · have hs := log_nonneg h
    rw [log_mul np.ne' he.ne'] at hs
    have hz : (1 + log a)^2 ≤ (1 + log n)^2 := by
      nlinarith [mul_nonneg (show 0 ≤ log n - log a by linarith)
        (show 0 ≤ 2 + log n + log a by linarith)]
    nlinarith [mul_le_mul_of_nonneg_left hz ha, show (0:ℝ) ≤ 8/n by positivity,
      mul_nonneg ha (sq_nonneg (1 + log n))]

theorem entropy_norm {n : ℕ} (hn : 1 ≤ (n:ℝ)) (p : Fin n → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1) :
    ∑ i, p i * (1 + log (p i))^2 ≤ 2*(1+log n)^2 + 8 := by
  have h1 (i : Fin n) : p i ≤ 1 := by
    rw [← hs]
    exact single_le_sum (f := p) (fun j _ => hp j) (mem_univ i)
  have h := sum_le_sum (s := (univ : Finset (Fin n)))
    (fun i _ => log_budget hn (p i) (hp i) (h1 i))
  rw [sum_add_distrib, ← sum_mul, ← mul_sum, hs, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one, mul_div_cancel₀ _ (show (n:ℝ) ≠ 0 by linarith)] at h
  exact h
theorem setup_all (a b : ℝ) (z : ℂ) (hz : a = 0 ∨ b = 0 → z = 0) :
    (a-z) * ((1+V a b : ℝ) : ℂ) - (z-b)*((1+V b a : ℝ) : ℂ) = (gap a b : ℂ) := by
  by_cases ha : a = 0
  · simp [ha, hz (.inl ha), gap, V, overlap]
  by_cases hb : b = 0
  · simp [hb, hz (.inr hb), gap, V, overlap]
  exact setup_filter a b ha hb z

theorem entropy_all (a b : ℝ) (z : ℂ) (hz : a = 0 ∨ b = 0 → z = 0) :
    (a-z) * ((log a + b*J a b : ℝ) : ℂ) + (z-b)*((log b + a*J b a : ℝ) : ℂ) =
      ((a*log a-b*log b : ℝ) : ℂ) := by
  by_cases ha : a = 0
  · simp [ha, hz (.inl ha)]
  by_cases hb : b = 0
  · simp [hb, hz (.inr hb)]
  exact entropy_filter a b ha hb z

theorem aggregate {n : ℕ} (p q : Fin n → ℝ) (z : Fin n → ℂ)
    (hz : ∀ i, p i = 0 ∨ q i = 0 → z i = 0) :
    (∑ i, ((p i-z i) * ((log (p i) + q i * J (p i) (q i) : ℝ) : ℂ) +
      (z i-q i)*((log (q i) + p i * J (q i) (p i) : ℝ) : ℂ))) =
      (((∑ i, p i * log (p i)) - ∑ i, q i * log (q i) : ℝ) : ℂ) := by
  rw [← sum_sub_distrib, Complex.ofReal_sum]
  exact sum_congr rfl (fun i _ => entropy_all _ _ _ (hz i))

end Abilitesophi.Witness
