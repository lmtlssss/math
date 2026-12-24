import RaysFacts
import RaysAdjoint
noncomputable section
namespace Thread.Rays
variable {n : ℕ}
attribute [local instance] InnerProductSpace.complexToReal

theorem L_bound (n : ℕ) : ‖L n‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro f
  rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), sq_norm, sq_norm]
  have h : Summable fun p => ‖f p‖ ^ 2 := by
    have h : Memℓp (fun i => f i) 2 := f.prop
    rw [memℓp_gen_iff (by simp : 0 < (2 : ENNReal).toReal)] at h
    norm_cast at h
  exact tsum_comp_le_tsum_of_inj h (fun _ => sq_nonneg _) inj

theorem K_C (w : Fin n) (z : Space n) : K w (C n z) = K w z := by
  simp only [K,mul_apply_eq_comp,C_C]
theorem C_K (w : Fin n) (z : Space n) : C n (K w z) = K w z := by
  simp only [K,mul_apply_eq_comp,C_C]

theorem H_C (w : Fin n) (z : Space n) :
    H w (C n z) = K w z + D n (star (L n) ((F n).starProjection z)) := by
  simp [H, mul_apply_eq_comp,K_C,D_C,F_C]
theorem C_H (w : Fin n) (z : Space n) :
    C n (H w z) = K w z + (F n).starProjection (L n (D n z)) := by
  simp [H, mul_apply_eq_comp,C_K,C_D,C_F]

theorem junction (w : Fin n) :
    Interaction.Junction (Tails.generator (H w)) (Tails.generator (K w))
      ((C n).restrictScalars ℝ) ((F n).starProjection.restrictScalars ℝ) := by
  refine ⟨conservative (selfAdjoint_H w), conservative (selfAdjoint_K w),
    ?_, ?_, ?_, F_C, (F n).norm_starProjection_apply_le⟩
  · intro z
    change ‖(-Complex.I) • H w (C n z) - (-Complex.I) • K w (C n z)‖ ≤
      ‖(F n).starProjection z‖
    rw [← smul_sub,H_C,K_C,add_sub_cancel_left,norm_smul,norm_neg,Complex.norm_I,one_mul]
    apply ((ret n)ᗮ.norm_starProjection_apply_le _).trans
    apply ((star (L n)).le_opNorm _).trans
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint.norm_map]
    exact mul_le_of_le_one_left (norm_nonneg _) (L_bound n)
  · intro z
    change ‖C n ((-Complex.I) • H w z) - (-Complex.I) • K w (C n z)‖ ≤ ‖z‖
    rw [map_smul,← smul_sub,C_H,K_C,add_sub_cancel_left,norm_smul,norm_neg,Complex.norm_I,one_mul]
    apply ((F n).norm_starProjection_apply_le _).trans
    apply ((L n).le_opNorm _).trans
    exact (mul_le_of_le_one_left (norm_nonneg _) (L_bound n)).trans
      ((ret n)ᗮ.norm_starProjection_apply_le _)
  · intro z
    change C n ((-Complex.I) • H w (C n z)) = (-Complex.I) • K w (C n z)
    rw [map_smul,C_H,D_C,map_zero,map_zero,add_zero]

end Thread.Rays
