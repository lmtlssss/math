import UniversalRead
import RaysColumns
import RaysCore
import RaysJunction

/-! Theorem 3. No abstract path, operator, spectral, or symmetry assumptions. -/
noncomputable section
namespace Thread.Rays
open Tails Set

theorem three_entrances {N : ℕ} (hN : 2 ≤ N) :
    ∃ t ∈ Ioo 0 (crossEnd N), sameReading N t := by
  let w₀ : Fin N := ⟨0,by omega⟩
  have hk : ∀ i, K w₀ (e false i) = Clique.coreColumn (e false) (a N) w₀ i := by
    intro i
    simp [K_e,Clique.coreColumn]
  obtain ⟨t,ht,h⟩ := Tails.agreement hN w₀
      (Launch.embed (e (n:=N)) (Fin 2)) H selfAdjoint_H (K w₀) (C N) (F N)
      (Launch.plane (e (n:=N))) e (a N) (orthonormal_e N false) (orthonormal_a N)
      (Launch.send _ _) (junction w₀) hk (K_a w₀)
      (C_e false) (C_a N) F_e (F_a N) (heads_sector N)
      (Launch.preserved _ bright_dark) (Launch.inter _ bright_dark) (Launch.inside _)
      (ray N) (rayBasis N) (fun b i => ((rayBasis N).repr_symm_single (.inl (b,i))).symm)
      (fun j k => ((rayBasis N).repr_symm_single (.inr (j,k))).symm)
      (fun _ => rfl) le_rfl H_e H_a H_tail
  refine ⟨t,ht,every_register ?_⟩
  intro w a b
  have q := h w 0 a b
  rw [nondemolition, Launch.send] at q
  unfold recover W launch
  rw [q]
  split <;> simp [Launch.send]

/-- The squared norm of each returned answer branch is exactly zero or one. -/
theorem exact_readout {N : ℕ} (hN : 2 ≤ N) :
    ∃ t ∈ Ioo 0 (crossEnd N), sameReading N t ∧
      ∀ (w : Fin N) (a b : Bool),
        ‖recover w t a b‖ ^ 2 = if a = b then (1 : ℝ) else 0 := by
  obtain ⟨t,ht,r⟩ := three_entrances hN
  refine ⟨t,ht,r,?_⟩
  intro w a b
  have hl : ‖launch N b‖ = 1 :=
    Clique.norm_uniform (by omega : 0 < N) (orthonormal_e N b)
  rw [(r w 2 0 a b).2]
  split <;> simp [hl]

end Thread.Rays

