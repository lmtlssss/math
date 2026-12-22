import Dual

/-! A product input turns the conjugate pair of queries into an ordinary
preparation on the first register. Summing over the second preserves each
output weight exactly. -/
noncomputable section
namespace Abilitesophi.Double
open Circuit Bridge Real

variable {L D : Type} [Fintype L] [Fintype D]

def pair (x : Space L) (y : Space D) : Space (L × D) :=
  WithLp.toLp 2 (fun p => x p.1 * y p.2)

theorem row_pair (x : Space L) (y : Space D) (i : L) :
    row (pair x y) i = x i • y := rfl

theorem pair_norm (x : Space L) (y : Space D) :
    ‖pair x y‖^2 = ‖x‖^2 * ‖y‖^2 := by
  rw [row_norm,EuclideanSpace.norm_sq_eq x,Finset.sum_mul]
  simp only [row_pair,norm_smul,mul_pow]

theorem second_pair (U : Gate L) (x y : Space L) :
    second U (pair x y) = pair x (U y) := by
  ext p : 1
  change U (x p.1 • y) p.2 = _
  rw [map_smul]
  rfl

theorem swap_pair (x y : Space L) : swap L (pair x y) = pair y x := by
  ext p : 1
  exact mul_comm (x p.2) (y p.1)

theorem both_pair (U : Gate L) (x y : Space L) :
    both U (pair x y) = pair (U x) (U.symm y) := by
  simp only [both,LinearIsometryEquiv.trans_apply,second_pair,swap_pair]

variable {N d : ℕ}

def nested : State (Fin N) D ≃ₗᵢ[ℂ] Relative.Reg N (Space D) where
  toFun u := WithLp.toLp 2 (row u)
  invFun v := WithLp.toLp 2 (fun p => v p.1 p.2)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' u := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [PiLp.norm_sq_eq_of_L2,row_norm u]
    rfl

def dblEnc (_hn : 2 ≤ N) (_hd : 0 < d) :
    Space (Full N d × Full N d) ≃ₗᵢ[ℂ] Relative.Reg N (Space (Fin d × Full N d)) :=
  (Bridge.perm (Equiv.prodAssoc (Fin N) (Fin d) (Full N d)).symm).trans nested

def dblZero (hn : 2 ≤ N) (hd : 0 < d) : Space (Full N d × Full N d) :=
  pair (fullZero hn hd) (fullZero hn hd)

theorem full_unit (hn : 2 ≤ N) (hd : 0 < d) : ‖fullZero hn hd‖ = 1 := by
  simpa only [LinearIsometryEquiv.norm_map] using fullBlank hn hd

theorem dblBlank (hn : 2 ≤ N) (hd : 0 < d) :
    ‖dblEnc hn hd (dblZero hn hd)‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [LinearIsometryEquiv.norm_map,dblZero,pair_norm,full_unit,one_pow,one_mul]

theorem dbl_weight (hn : 2 ≤ N) (hd : 0 < d) (U : Gate (Full N d)) (i : Fin N) :
    ‖dblEnc hn hd (both U (dblZero hn hd)) i‖^2 =
      ‖row (U (fullZero hn hd)) i‖^2 := by
  rw [dblZero,both_pair]
  change ‖pair (row (U (fullZero hn hd)) i) (U.symm (fullZero hn hd))‖^2 = _
  rw [pair_norm,LinearIsometryEquiv.norm_map,full_unit,one_pow,mul_one]

theorem dblAgree (hn : 2 ≤ N) (hd : 0 < d) (U : Gate (Full N d)) :
    Relative.entropyOf (dblEnc hn hd (both U (dblZero hn hd))) = fullEntropy hn hd U := by
  unfold Relative.entropyOf fullEntropy
  simp_rw [dbl_weight]

end Abilitesophi.Double
