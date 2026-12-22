import JointPrice

/-! A quantitative test of the proposed stronger uniform lower order.
No comparison with an oracle that returns a row count is assumed. -/
noncomputable section
namespace Abilitesophi.Plain
open Real

theorem diagonal {N : ℕ} (hn : 32 ≤ N) :
    (complexity (N:=N) (ε:=(N:ℝ)⁻¹) (by omega)
      (inv_pos.mpr (by exact_mod_cast (show 0 < N by omega)))
      (by rw [← one_div]; exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hn)) : ℝ) ≤
      240000004 * ((N:ℝ) * (1 + log N)) := by
  have h : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have he : (N:ℝ)⁻¹ ≤ 1/32 := by
    rw [← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hn)
  apply (shannon (N:=N) (by omega) (inv_pos.mpr h) he).2.trans_eq
  rw [div_inv_eq_mul,div_inv_eq_mul,← sq,sqrt_sq h.le]
  ring

theorem separation {c : ℝ} (hc : 0 < c) (B : ℕ) :
    ∃ (N : ℕ) (hn : 32 ≤ N) (he : 0 < (N:ℝ)⁻¹) (hs : (N:ℝ)⁻¹ ≤ 1/32),
    B ≤ N ∧ (complexity (N:=N) (by omega) he hs : ℝ) < c * (√N / (N:ℝ)⁻¹) := by
  let a := 4 * 240000004 / c
  obtain ⟨N,h⟩ := exists_nat_gt (max (max (B:ℝ) 32) (a^4))
  obtain ⟨hb,hx⟩ := max_lt_iff.mp h
  obtain ⟨hb,hn⟩ := max_lt_iff.mp hb
  have hn' : 32 ≤ N := by exact_mod_cast hn.le
  have np : 0 < (N:ℝ) := by linarith
  have he := inv_pos.mpr np
  have hs : (N:ℝ)⁻¹ ≤ 1/32 := by
    rw [← one_div]
    exact one_div_le_one_div_of_le (by norm_num) hn.le
  refine ⟨N,hn',he,hs,by exact_mod_cast hb.le,(diagonal hn').trans_lt ?_⟩
  have hp : 0 < a := by unfold a; positivity
  have hq : a < √(√(N:ℝ)) := by
    rw [lt_sqrt hp.le,lt_sqrt (sq_nonneg _)]
    rwa [← pow_mul]
  have hr : 4 * 240000004 < c * √(√(N:ℝ)) := by
    rw [mul_comm c]
    exact (div_lt_iff₀ hc).mp hq
  have p : 0 < √(√(N:ℝ)) := by positivity
  have u := log_le_sub_one_of_pos p
  rw [log_sqrt (by positivity),log_sqrt np.le] at u
  have v := mul_lt_mul_of_pos_right hr p
  rw [mul_assoc c,Real.mul_self_sqrt (by positivity)] at v
  have k : 240000004 * (1 + log N) < c * √(N:ℝ) := by linarith
  rw [div_inv_eq_mul,mul_comm (N:ℝ),← mul_assoc, ← mul_assoc]
  exact mul_lt_mul_of_pos_right k np

end Abilitesophi.Plain
