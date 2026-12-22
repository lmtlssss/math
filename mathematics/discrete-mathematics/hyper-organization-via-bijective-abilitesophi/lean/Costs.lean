import FejerRate

/-! Uniform choices of the sample count, alphabet threshold and query
budget in §19. Constants depend only on the fixed accuracy and mark density. -/
noncomputable section
namespace Abilitesophi.Costs
open Real

theorem variance {c L : ℝ} (hc : 0 < c) (hL : 1 ≤ L)
    (large : (7776 / c^2)^2 ≤ L) :
    4*(1+log L)^2/L ≤ c^2/24 := by
  have lp : 0 < L := by linarith
  have one : 1 ≤ √L := le_sqrt_of_sq_le (by simpa using hL)
  have target : 7776 / c^2 ≤ √L := le_sqrt_of_sq_le large
  have tg := (div_le_iff₀ (by positivity : 0 < c^2)).mp target
  have bound := (Fejer.log_est hL).trans
    (mul_le_mul_of_nonneg_left (Fejer.root_self one) (by norm_num : (0:ℝ) ≤ 81))
  have b := mul_le_mul_of_nonneg_right tg (sqrt_nonneg L)
  rw [mul_right_comm (√L) (c^2), ← sq, sq_sqrt lp.le] at b
  rw [div_le_iff₀ lp]
  linarith

theorem rotation {t n q : ℝ} (ht : 0 < t) (hn : 1 ≤ n)
    (hq : q * √(t / n^2) ≤ π/4) :
    q + 1 ≤ (π/(4*√t)+1) * n := by
  have hn' : 0 < n := by linarith
  have ht' : 0 < √t := by positivity
  rw [sqrt_div ht.le,sqrt_sq hn'.le] at hq
  have h : q ≤ π/(4*√t) * n := by
    field_simp at hq ⊢
    linarith
  linarith

theorem uniform (c t : ℝ) (hc : 0 < c) (ht : 0 < t) :
    ∃ (C : ℕ) (K : ℝ) (N₀ : ℕ), 0 < C ∧ 0 < K ∧ 0 < N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      let l := C*N
      ((N:ℝ)-1)/l ≤ c/2 ∧ 4*(1+log l)^2/l ≤ c^2/24 ∧ t/(N:ℝ)^2 ≤ 1/2 ∧
      ∀ q : ℕ, q * √(t/(N:ℝ)^2) ≤ π/4 → 12*(l:ℝ)*(q+1) ≤ K*(N:ℝ)^2 := by
  obtain ⟨C,hC⟩ := exists_nat_gt (2/c)
  obtain ⟨N₀,h₀⟩ := exists_nat_gt (max (2*t) ((7776/c^2)^2))
  have cp : 0 < (C:ℝ) := lt_trans (by positivity) hC
  have cpos : 0 < C := by exact_mod_cast cp
  have nt := (le_max_left _ _).trans_lt h₀
  have vp := (le_max_right _ _).trans_lt h₀
  have npos : 0 < N₀ := by exact_mod_cast (show (0:ℝ) < N₀ by linarith)
  refine ⟨C,12*(C:ℝ)*(π/(4*√t)+1),N₀,cpos,by positivity,npos,?_⟩
  intro N hn l
  have h : (N₀:ℝ) ≤ N := by exact_mod_cast hn
  have np : 1 ≤ (N:ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have np' : 0 < (N:ℝ) := by linarith
  have cl : 1 ≤ (C:ℝ) := by exact_mod_cast (show 1 ≤ C by omega)
  have eq : (l:ℝ) = C*(N:ℝ) := Nat.cast_mul C N
  have le : (N:ℝ) ≤ l := by rw [eq]; exact le_mul_of_one_le_left np'.le cl
  refine ⟨?_,variance hc (np.trans le) ((vp.le.trans h).trans le),?_,?_⟩
  · rw [div_le_iff₀ (np'.trans_le le),eq]
    linarith [mul_le_mul_of_nonneg_right ((div_lt_iff₀ hc).mp hC).le np'.le]
  · rw [div_le_iff₀ (by positivity : 0 < (N:ℝ)^2)]
    nlinarith [nt.le.trans h]
  · intro q hq
    rw [eq]
    apply (mul_le_mul_of_nonneg_left (rotation ht np hq)
      (by positivity : (0:ℝ) ≤ 12 * ((C:ℝ)*N))).trans_eq
    ring

end Abilitesophi.Costs
