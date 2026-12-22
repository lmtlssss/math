import Born
import CircuitPlane

/-! Switch between a flat register with a distinguished zero label and the
nested register of the state conversion algorithm. -/
noncomputable section
namespace Abilitesophi.Bridge
open Circuit Real

abbrev J (N : ℕ) := Fin (N-1)
abbrev R (N : ℕ) := Circuit.Reg (J N)
abbrev H (N : ℕ) := Circuit.Space (Option (J N))
abbrev Q (N : ℕ) := Relative.Reg N (H N)

variable {N : ℕ}

def idx (hn : 2 ≤ N) : Fin N ≃ Option (J N) :=
  Fintype.equivOfCardEq (by simp [J]; omega)

def enc (hn : 2 ≤ N) : Circuit.Space (R N) ≃ₗᵢ[ℂ] Q N where
  toFun u := WithLp.toLp 2 (fun i => row u (idx hn i))
  invFun v := WithLp.toLp 2 (fun p => v ((idx hn).symm p.1) p.2)
  left_inv u := by
    ext p : 1
    simp [row]
  right_inv v := by
    ext i : 1
    simp [row]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' u := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [PiLp.norm_sq_eq_of_L2,row_norm u]
    exact Equiv.sum_comp (idx hn) (fun i => ‖row u i‖^2)

theorem blank (hn : 2 ≤ N) : ‖enc hn (Circuit.zeroKet (J N))‖ = 1 := by
  rw [LinearIsometryEquiv.norm_map,zero_norm]

theorem label (hn : 2 ≤ N) (O : Circuit.Gate (R N)) (i : Fin N) :
    ‖enc hn (O (Circuit.zeroKet (J N))) i‖^2 = Circuit.weight O (idx hn i) := by
  change ‖row (O (zeroKet (J N))) (idx hn i)‖^2 = _
  rw [EuclideanSpace.norm_sq_eq]
  rfl

theorem agree (hn : 2 ≤ N) (O : Circuit.Gate (R N)) :
    Relative.entropyOf (enc hn (O (Circuit.zeroKet (J N)))) = Circuit.entropy O := by
  unfold Relative.entropyOf Circuit.entropy
  simp_rw [label]
  exact congrArg Neg.neg (Equiv.sum_comp (idx hn) (fun i => weight O i * log (weight O i)))

end Abilitesophi.Bridge
