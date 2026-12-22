import General

/-! Forward on the first register, inverse on the second. -/
noncomputable section
namespace Abilitesophi.Double
open Circuit

variable {L : Type} [Fintype L]

def rows (U : Gate L) (x : Space (L × L)) : Space (L × L) :=
  WithLp.toLp 2 (fun p => U (row x p.1) p.2)

theorem rows_row (U : Gate L) (x : Space (L × L)) (i : L) :
    row (rows U x) i = U (row x i) := rfl

def second (U : Gate L) : Gate (L × L) where
  toFun := rows U
  invFun := rows U.symm
  left_inv x := by
    ext p : 1
    change U.symm (U (row x p.1)) p.2 = _
    rw [LinearIsometryEquiv.symm_apply_apply]
    rfl
  right_inv x := by
    ext p : 1
    change U (U.symm (row x p.1)) p.2 = _
    rw [LinearIsometryEquiv.apply_symm_apply]
    rfl
  map_add' x y := by
    ext p : 1
    change U (row x p.1 + row y p.1) p.2 = _
    rw [map_add]
    rfl
  map_smul' c x := by
    ext p : 1
    change U (c • row x p.1) p.2 = _
    rw [map_smul]
    rfl
  norm_map' x := by
    change ‖rows U x‖ = ‖x‖
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [row_norm,row_norm x]
    simp only [rows_row,LinearIsometryEquiv.norm_map]

theorem second_row (U : Gate L) (x : Space (L × L)) (i : L) :
    row (second U x) i = U (row x i) := rfl

def swap (L : Type) [Fintype L] : Gate (L × L) :=
  Bridge.perm (Equiv.prodComm L L)

theorem swap_apply (x : Space (L × L)) (i j : L) : swap L x (i,j) = x (j,i) := rfl

theorem swap_symm (x : Space (L × L)) : (swap L).symm x = swap L x := rfl

def both (U : Gate L) : Gate (L × L) :=
  (((second U.symm).trans (swap L)).trans (second U)).trans (swap L)

end Abilitesophi.Double
