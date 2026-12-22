import DialRead

noncomputable section
namespace Abilitesophi.Dial
open Finset Real

abbrev Register (M : ℕ) := EuclideanSpace ℂ (Fin M)
variable {M : ℕ}

def pad (x : Register M) (j : ℕ) : ℂ := if h : j < M then x ⟨j,h⟩ else 0
def vector (M : ℕ) (v : ℕ → ℂ) : Register M := WithLp.toLp 2 (fun j => v j.val)

theorem nrm (M : ℕ) (v : ℕ → ℂ) :
    ‖vector M v‖^2 = ∑ j ∈ range M, ‖v j‖^2 := by
  rw [EuclideanSpace.norm_sq_eq, ← Fin.sum_univ_eq_sum_range]
  rfl

theorem undo (x : Register M) : vector M (pad x) = x := by
  ext j
  simp [vector,pad]

def unit (hm : 0 < M) : Register M ≃ₗᵢ[ℂ] Register M :=
  let L : Register M →ₗ[ℂ] Register M :=
    { toFun := fun x => vector M (fft M (pad x))
      map_add' := by
        intro x y
        ext k
        simp [vector,fft,pad,apply_dite,mul_add]
        rw [← sum_add_distrib]
        refine sum_congr rfl fun j hj => ?_
        simp [mem_range.mp hj]
      map_smul' := by
        intro c x
        ext k
        simp [vector,fft,pad,apply_dite,smul_eq_mul,mul_sum,mul_left_comm] }
  let U : Register M →ₗᵢ[ℂ] Register M :=
    { toLinearMap := L
      norm_map' := by
        intro x
        change ‖vector M (fft M (pad x))‖ = _
        apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
        rw [nrm,parseval hm,← nrm,undo] }
  U.toLinearIsometryEquiv rfl

theorem phase_success (hm : 0 < M) {A S η : ℝ} (ha : 0 < A) (hs : 0 ≤ S)
    (hs' : S ≤ A/4) (budget : 40*A ≤ η*M) (u : Register M) (hn : ‖u‖ = 1)
    (hd : ‖u - vector M (phi M (M*S/A))‖ ≤ 6/100) :
    (2:ℝ)/3 ≤ ∑ k ∈ (univ : Finset (Fin M)).filter
      (fun k => |estimate M A k.val - S| ≤ η), ‖unit hm u k‖ ^ 2 := by
  have h₁ : (∑ j ∈ range M, ‖pad u j‖^2) = 1 := by rw [← nrm,undo,hn,one_pow]
  have h₂ : (∑ j ∈ range M, ‖pad u j - phi M (M*S/A) j‖ ^ 2) ≤ (6/100:ℝ)^2 := by
    rw [← nrm M (fun j => pad u j - phi M (M*S/A) j)]
    change ‖vector M (pad u) - vector M (phi M (M*S/A))‖^2 ≤ _
    rw [undo]
    exact pow_le_pow_left₀ (norm_nonneg _) hd 2
  have q := success hm ha hs hs' budget _ h₁ h₂
  rw [sum_filter,← Fin.sum_univ_eq_sum_range] at q
  rw [sum_filter]
  exact q

end Abilitesophi.Dial
