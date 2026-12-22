import Net
import Output
import Heavy
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

noncomputable section
namespace Abilitesophi.Relative
open Real Finset
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {n m : ℕ}

def entropyOf (y : Reg n H) := - ∑ j, ‖y j‖^2 * log (‖y j‖^2)

omit [InnerProductSpace ℂ H] in
theorem entropy_range (hn : 2 ≤ (n:ℝ)) (y : Reg n H) (h : ‖y‖ = 1) :
    0 ≤ entropyOf y ∧ entropyOf y ≤ log n := by
  let p := fun j => ‖y j‖^2
  have ht : ∑ j, p j = 1 := by
    unfold p
    rw [← PiLp.norm_sq_eq_of_L2,h,one_pow]
  have np : 0 < (n : ℝ) := by linarith
  have hp (j) : 0 ≤ p j := sq_nonneg _
  have hu (j) : p j ≤ 1 :=
    (single_le_sum (f:=p) (fun k _ => hp k) (mem_univ j)).trans_eq ht
  change 0 ≤ -∑ j, p j * log (p j) ∧ -∑ j, p j * log (p j) ≤ log n
  constructor
  · exact neg_nonneg.mpr (sum_nonpos fun j _ =>
      mul_nonpos_of_nonneg_of_nonpos (hp j) (Real.log_nonpos (hp j) (hu j)))
  · have he (j) : p j - (n:ℝ)⁻¹ ≤ p j * log (p j) + p j * log n := by
      rcases (hp j).eq_or_lt with hz | hpos
      · rw [← hz]
        simp
      · have a := Heavy.kl_piece hpos (inv_pos.mpr np)
        rw [log_inv] at a
        linarith
    have b := sum_le_sum (s:=univ) (fun j _ => he j)
    rw [sum_sub_distrib,sum_add_distrib,← sum_mul,ht,sum_const,card_univ,
      Fintype.card_fin,nsmul_eq_mul,mul_inv_cancel₀ np.ne'] at b
    linarith

variable [FiniteDimensional ℂ H]

theorem entropy_cont (s : Reg n H) :
    Continuous (fun O : Net.Oracle (Reg n H) => entropyOf (Net.gate O s)) := by
  apply Continuous.neg
  apply continuous_finsetSum
  intro j _
  exact Real.continuous_mul_log.comp
    ((((PiLp.continuous_apply 2 _ j).comp (Net.eval_cont s)).norm).pow 2)

theorem target_cont (s : Reg n H) (u : Fin m → ℝ) :
    Continuous (fun O : Net.Oracle (Reg n H) => target (entropyOf (Net.gate O s)) u) := by
  have h := entropy_cont s
  unfold target ph
  apply Continuous.comp (PiLp.continuous_toLp 2 _)
  apply continuous_pi
  intro j
  exact continuous_const.mul (Complex.continuous_exp.comp
    (((Complex.continuous_ofReal.comp h).mul continuous_const).mul continuous_const))

theorem uniform_prepare (s : Reg n H) (hs : ‖s‖ = 1) (hn : 2 ≤ (n:ℝ))
    {A : ℝ} (ha : 0 < A) (hm : 0 < m)
    (hL : ∀ D : Device (Reg n H) m, ∀ w : Dial.Register m, ‖w‖ = 1 →
      ∀ B : ℝ, (D.T:ℝ) < B → ∀ U V : Net.Oracle (Reg n H),
      dist (output D w (Net.gate U)) (output D w (Net.gate V)) ≤ (B+1)^3 * dist U V) :
    let u := frequencies m A
    ∃ D : Device (Reg n H) m, (D.T:ℝ) < limit n (2*π*m/A) ∧
      ∀ O : Reg n H ≃ₗᵢ[ℂ] Reg n H,
        ‖output D (target 0 u) O - target (entropyOf (O s)) u‖ ≤ 6/100 := by
  intro u
  let B := limit n (2*π*m/A)
  let alg (D : Device (Reg n H) m) (V : Net.Oracle (Reg n H)) :=
    output D (target 0 u) (Net.gate V)
  have small (z : Finset (Net.Oracle (Reg n H))) :
      ∃ D : Device (Reg n H) m, (D.T:ℝ) < B ∧ ∀ V ∈ z,
      dist (alg D V) (target (entropyOf (Net.gate V s)) u) ≤ 3/100 := by
    obtain ⟨D,hd,b⟩ := prepare_finite (fun i : z => Net.gate i.val) s hs hn ha hm
    refine ⟨D,hd,fun V hv => ?_⟩
    rw [dist_eq_norm]
    exact b ⟨V,hv⟩
  obtain ⟨D, hd, h⟩ := Net.uniform (target_cont s u) alg (fun D => (D.T:ℝ) < B)
      ((B+1)^3) (fun D hd => hL D _ (target_unit _ _ hm) B hd) small
  refine ⟨D,hd,fun O => ?_⟩
  have e := h (Net.point O)
  unfold alg at e
  rw [Net.gate_point, dist_eq_norm] at e
  exact e

end Abilitesophi.Relative
