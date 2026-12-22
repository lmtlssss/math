import RowTable
import Comparison

/-! The crossover in §10 and the two price comparisons in §19. -/
noncomputable section
namespace Abilitesophi.Scale
open Real Finset RowTable Marked Retry Concentration

theorem threshold {N ε : ℝ} (hn : 1 < N) (he : 0 < ε) :
    (√(N / ε) ≤ log N / ε ↔ ε ≤ (log N)^2 / N) ∧
    (√(N / ε) = log N / ε ↔ ε = (log N)^2 / N) := by
  have hp : 0 < N := by linarith
  have hl := log_pos hn
  have h : (√(N / ε))^2 = N / ε := sq_sqrt (by positivity)
  constructor
  · rw [← sq_le_sq₀ (sqrt_nonneg _) (by positivity), h, div_pow,
      le_div_iff₀ hp]
    field_simp
  · rw [← sq_eq_sq₀ (sqrt_nonneg _) (by positivity), h, div_pow]
    field_simp

theorem ratio {N : ℕ} (hn : 32 ≤ N) (he : 0 < (N:ℝ)⁻¹) (hs : (N:ℝ)⁻¹ ≤ 1/32) :
    (Plain.complexity (N:=N) (by omega) he hs : ℝ) / (√N / (N:ℝ)⁻¹) ≤
      240000004 * (1 + log N) / √N := by
  have hp : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  rw [div_inv_eq_mul,div_le_iff₀ (by positivity)]
  apply (Plain.diagonal hn).trans_eq
  field_simp

theorem rotation_close {θ : ℝ} (hp : 0 < θ) :
    |(2 * (⌊π/(4*θ)⌋₊:ℝ)+1)*θ - π/2| ≤ θ := by
  have h := Nat.floor_le (show 0 ≤ π/(4*θ) by positivity)
  have g := Nat.lt_floor_add_one (π/(4*θ))
  rw [le_div_iff₀ (by positivity)] at h
  rw [div_lt_iff₀ (by positivity)] at g
  rw [abs_le]
  constructor <;> linarith

theorem powers {K a : ℝ} (ha : 0 < a) :
    ∃ B : ℕ, ∀ N : ℕ, B ≤ N → K * (N:ℝ)^2 < a * √(N:ℝ) * (N:ℝ)^2 := by
  obtain ⟨B,h⟩ := exists_nat_gt ((K/a)^2)
  refine ⟨B,fun N hn => ?_⟩
  have s : (K/a)^2 < N := h.trans_le (by exact_mod_cast hn)
  have hp := (sq_nonneg _).trans_lt s
  have r : K/a < √(N:ℝ) := by
    by_cases hk : 0 ≤ K/a
    · exact (lt_sqrt hk).mpr s
    · exact (lt_of_not_ge hk).trans (by positivity)
  have k := (div_lt_iff₀ ha).mp r
  rw [mul_comm] at k
  exact mul_lt_mul_of_pos_right k (by positivity)

/-- For every proposed positive constant multiplying √N · k, the same
fixed-error method beats that charge on all sufficiently large promised
tables with k = N². The choice of sample count is independent of that constant. -/
theorem rows (c t : ℝ) (hc : 0 < c) (ht : 0 < t) :
    ∃ C : ℕ, 0 < C ∧ ∀ a : ℝ, 0 < a → ∃ B : ℕ, ∀ N : ℕ, B ≤ N →
    let q := chosen (t / (N:ℝ)^2)
    let l := C*N
    ∀ f : Table N → Bool, (count f true:ℝ) = t*N →
    12*(l:ℝ)*(q+1) < a * √(N:ℝ) * (N:ℝ)^2 ∧
    ∃ (p : ℝ) (hr : ∀ i, 0 ≤ rowLaw f i) (sum : ∑ i, rowLaw f i = 1),
      1/2 ≤ p ∧ p ≤ 1 ∧
      (∀ i, (∑ j ∈ hits f i,
        (Marked.run f (fun _ => 1/√(Fintype.card (Table N):ℝ)) q j)^2) = p * rowLaw f i) ∧
      (2:ℝ)/3 ≤ collect (weighted (rowLaw f) hr sum) p (12*l) l (good f c l) := by
  obtain ⟨C,K,N₀,hC,_,H⟩ := experiment c t hc ht
  refine ⟨C,hC,fun a ha => ?_⟩
  obtain ⟨B,b⟩ := powers (K:=K) ha
  refine ⟨max N₀ B,?_⟩
  intro N hn q l f hf
  obtain ⟨x,y⟩ := max_le_iff.mp hn
  obtain ⟨lim,acc⟩ := H N x f hf
  exact ⟨lim.trans_lt (b N y),acc⟩

end Abilitesophi.Scale
