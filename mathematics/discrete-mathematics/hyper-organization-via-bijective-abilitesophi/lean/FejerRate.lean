import Fejer
noncomputable section
namespace Abilitesophi.Fejer
open Real Abilitesophi.Concentration

theorem root_self {x : ℝ} (h : 1 ≤ x) : √x ≤ x := by
  rw [Real.sqrt_le_iff]
  constructor <;> nlinarith

def depth (n : ℕ) := ⌊√(n:ℝ)/2^35⌋₊

theorem log_est {x : ℝ} (hx : 1 ≤ x) :
    (1+log x)^2 ≤ 81 * √(√x) := by
  have xp : 0 < x := by linarith
  have xp' : 0 < √x := by positivity
  have xp'' : 0 < √(√x) := by positivity
  have a := log_le_sub_one_of_pos (sqrt_pos.mpr xp'')
  rw [log_sqrt xp''.le, log_sqrt xp'.le, log_sqrt xp.le] at a
  have b : 1+log x ≤ 9*√(√(√x)) := by linarith [sqrt_nonneg (√(√x))]
  have c := pow_le_pow_left₀ (show 0 ≤ 1+log x by linarith [log_nonneg hx]) b 2
  rw [mul_pow, sq_sqrt xp''.le] at c
  linarith

theorem depth_scale {n : ℕ} (hn : 2^224 ≤ n) :
    2^56 ≤ √(√(n:ℝ)) ∧ √(n:ℝ) / 2^36 ≤ depth n ∧ (depth n:ℝ) ≤ √(n:ℝ) / 2^35 := by
  have a : (2:ℝ)^224 ≤ n := by exact_mod_cast hn
  have b : (2:ℝ)^112 ≤ √(n:ℝ) := by
    apply le_sqrt_of_sq_le
    norm_num at a ⊢
    exact a
  refine ⟨?_,?_,Nat.floor_le (by positivity)⟩
  · apply le_sqrt_of_sq_le
    norm_num at b ⊢
    exact b
  · unfold depth
    linarith [Nat.lt_floor_add_one (√(n:ℝ) / 2^35)]

theorem variance_budget {n : ℕ} (hn : 2^224 ≤ n) :
    (↑(n-1:ℕ) : ℝ) * (1 + log n)^2 *
        ((n:ℝ)⁻¹ * ((n:ℝ)⁻¹ + 1/(8*depth n))) ≤ 1/16 := by
  obtain ⟨large,lo,_⟩ := depth_scale hn
  have np : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have np' : 0 < (n:ℝ) := by linarith
  have t : 0 < √(√(n:ℝ)) := by positivity
  have y : 0 < √(n:ℝ) := by positivity
  have dp : 0 < (depth n:ℝ) := lt_of_lt_of_le (by positivity) lo
  have ns : (n:ℝ)⁻¹ ≤ 1 / √(n:ℝ) := by
    rw [← one_div]
    exact one_div_le_one_div_of_le y (root_self np)
  have ds : 1 / (8 * (depth n:ℝ)) ≤ 2^33 / √(n:ℝ) := by
    field_simp
    linarith
  have prod : (n:ℝ) * (81 * √(√(n:ℝ))) *
      ((n:ℝ)⁻¹ * (1 / √(n:ℝ) + 2^33 / √(n:ℝ))) ≤ 1/16 := by
    rw [← add_div]
    field_simp
    nlinarith [sq_sqrt y.le, mul_le_mul_of_nonneg_right large t.le]
  refine le_trans ?_ prod
  have ne : (↑(n-1:ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n 1
  gcongr
  exact log_est np

theorem parameters {n : ℕ} (hn : 2^224 ≤ n) :
    0 < depth n ∧ 4 * depth n ≤ 8*n ∧ 2 * depth n + ceiling (depth n) ≤ 8*n ∧
      512 * (ceiling (depth n) : ℝ)^2 * (n:ℝ)⁻¹ ≤ 1 := by
  obtain ⟨_,lo,hi⟩ := depth_scale hn
  have np : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have np' : 0 < (n:ℝ) := by linarith
  have dp : 0 < (depth n:ℝ) := lt_of_lt_of_le (by positivity) lo
  have r : 2^35 * depth n ≤ n := by
    have e : (2:ℝ)^35 * (depth n:ℝ) ≤ n := by linarith [root_self np]
    exact_mod_cast e
  refine ⟨by exact_mod_cast dp,by omega,by unfold ceiling; omega,?_⟩
  have e := pow_le_pow_left₀ dp.le hi 2
  rw [div_pow,sq_sqrt np'.le] at e
  unfold ceiling
  push_cast
  field_simp
  nlinarith

theorem large_gap {n : ℕ} (hn : 2^224 ≤ n) {ζ : ℂ} (h : IsPrimitiveRoot ζ (8*n)) :
    let Z := z ζ (n:ℝ)⁻¹
    let A := parameters hn
    let pos : 0 < (n:ℝ)⁻¹ := inv_pos.mpr (by exact_mod_cast (show 0 < n by omega))
    let base : ∀ t, (n:ℝ)⁻¹ ≤ Z t := fun t => (z_span (norm1 h (by omega)) _ t).1
    ∃ mid : ℝ, ∀ (p q : List (ℕ × Bool) → ℝ),
      (∀ t : List (ℕ × Bool), t.length = n-1 → 0 ≤ p t) →
      (∀ t : List (ℕ × Bool), t.length = n-1 → q t ≤ 1) →
      (∀ t : List (ℕ × Bool), t.length = n-1 → mid + 1 < score Z t → 2/3 ≤ p t) →
      (∀ t : List (ℕ × Bool), t.length = n-1 → score Z t + 1 < mid → q t ≤ 1/3) →
      1/4 ≤ |(iid (thinning (L h A.1 A.2.1) Z (n:ℝ)⁻¹ pos base) (n-1)).E p -
             (iid (thinning (K h A.1 A.2.1) Z (n:ℝ)⁻¹ pos base) (n-1)).E q| :=
  finite_gap h (parameters hn).1 (parameters hn).2.1 (parameters hn).2.2.1
    (by omega : 3 ≤ n) (parameters hn).2.2.2 (variance_budget hn)

/-- Rounding to the truncation order retains a fixed fraction of √n. -/
theorem order_scale {n : ℕ} (hn : 2^224 ≤ n) :
    let k := depth n / 2
    5 ≤ k ∧ 2*k ≤ depth n + 1 ∧ √(n:ℝ)/2^38 ≤ k := by
  intro k
  obtain ⟨large,lo,_⟩ := depth_scale hn
  have h : (2:ℝ)^112 ≤ √(n:ℝ) := by
    have e := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2^56) large 2
    rw [sq_sqrt (sqrt_nonneg _)] at e
    norm_num at e ⊢
    exact e
  have t : (10:ℝ) ≤ depth n := by linarith
  have t' : 10 ≤ depth n := by exact_mod_cast t
  have b : depth n ≤ 2*k+1 := by unfold k; omega
  have b' : (depth n:ℝ) ≤ 2*k+1 := by exact_mod_cast b
  refine ⟨by unfold k; omega,by unfold k; omega,?_⟩
  linarith

theorem query_scale {n q : ℕ} {ε : ℝ} (hn : 2^224 ≤ n) (he : 0 < ε)
    (cut : ((↑(depth n / 2 : ℕ) : ℝ))^2 < 128*(q:ℝ)^2*ε) :
    √(((n:ℝ)+1)/ε) / 2^42 < q := by
  have lo := (order_scale hn).2.2
  have e := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ √(n:ℝ)/2^38) lo 2
  rw [div_pow, sq_sqrt (by positivity)] at e
  have n1 : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have qp : 0 < (q:ℝ) := by
    by_contra! npos
    have hq : (q:ℝ) = 0 := le_antisymm npos (by positivity)
    rw [hq] at cut
    nlinarith
  rw [div_lt_iff₀ (by positivity),Real.sqrt_lt (by positivity) (by positivity),
    div_lt_iff₀ he]
  nlinarith
end Abilitesophi.Fejer
