import DialUnitary
noncomputable section
namespace Abilitesophi.Dial
open Finset Real
variable {M : ℕ}

theorem phase_eq (hm : 0 < M) {A : ℝ} (ha : 0 < A) (S : ℝ) (j : ℕ) :
    ((↑(√(M:ℝ)):ℂ)⁻¹ * Complex.exp ((S:ℂ)*Complex.I*(↑(2*Real.pi*(j:ℝ)/A):ℂ))) =
      phi M (M*S/A) j := by
  rw [phi,div_eq_inv_mul (_:ℂ) (↑(√(M:ℝ)):ℂ),rot,ph, ← Complex.exp_nat_mul]
  congr 2
  have hz : (M:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hz' : (A:ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  push_cast
  field_simp

theorem robust (hm : 0 < M) {A S η : ℝ} (ha : 0 < A) (hs : 0 ≤ S)
    (hs' : S ≤ A/4) (budget : 40*A ≤ η*M) (u : ℕ → ℂ)
    (hd : (∑ j ∈ range M, ‖u j - phi M (M*S/A) j‖^2) ≤ (6/100:ℝ)^2) :
    (2:ℝ)/3 ≤ ∑ k ∈ (range M).filter (fun k => |estimate M A k - S| ≤ η),
      ‖fft M u k‖ ^ 2 := by
  let P := fun k => |estimate M A k - S| ≤ η
  let bad := (range M).filter (fun k => ¬ P k)
  let x := (M:ℝ)*S/A
  have hx : 0 ≤ x := by unfold x; positivity
  have hu : x ≤ M/4 := by
    unfold x
    rw [div_le_iff₀ ha]
    nlinarith [show (0:ℝ) ≤ M from by positivity]
  have q : ∀ k ∈ bad, k < M ∧ 10 ≤ |wrap M x k| := by
    intro k hk
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hk
    exact ⟨mem_range.mp h₁, le_of_not_gt (fun h => h₂
      (good_reading hm ha hs hs' budget (mem_range.mp h₁) h))⟩
  have q₁ := ideal_bad hm hx hu bad q
  have q₂ : (∑ k ∈ range M, ‖fft M (phi M x) k - fft M u k‖^2) ≤ (6/100:ℝ)^2 := by
    simp_rw [← fft_sub]
    rw [parseval hm]
    simp_rw [norm_sub_rev (phi M x _) (u _)]
    exact hd
  have hn₁ := (parseval hm (phi M x)).trans (norm_phi hm x)
  have q₃ := stability M _ _ ((range M).filter P) (filter_subset _ _) hn₁ q₂
  have q₄ : (∑ k ∈ (range M).filter P, ‖fft M (phi M x) k‖ ^ 2) +
            (∑ k ∈ bad, ‖fft M (phi M x) k‖ ^ 2) = 1 := by
    unfold bad
    rw [sum_filter_add_sum_filter_not, hn₁]
  change (2:ℝ)/3 ≤ ∑ k ∈ (range M).filter P, ‖fft M u k‖ ^ 2
  linarith only [q₁,q₃,q₄]

theorem phase_robust (hm : 0 < M) {A S η : ℝ} (ha : 0 < A) (hs : 0 ≤ S)
    (hs' : S ≤ A/4) (budget : 40*A ≤ η*M) (u : Register M)
    (hd : ‖u - vector M (phi M (M*S/A))‖ ≤ 6/100) :
    (2:ℝ)/3 ≤ ∑ k ∈ (univ : Finset (Fin M)).filter
      (fun k => |estimate M A k.val - S| ≤ η), ‖unit hm u k‖ ^ 2 := by
  have h₂ : (∑ j ∈ range M, ‖pad u j - phi M (M*S/A) j‖ ^ 2) ≤ (6/100:ℝ)^2 := by
    rw [← nrm M (fun j => pad u j - phi M (M*S/A) j)]
    change ‖vector M (pad u) - vector M (phi M (M*S/A))‖^2 ≤ _
    rw [undo]
    exact pow_le_pow_left₀ (norm_nonneg _) hd 2
  have q := robust hm ha hs hs' budget _ h₂
  rw [sum_filter,← Fin.sum_univ_eq_sum_range] at q
  rw [sum_filter]
  exact q

end Abilitesophi.Dial
