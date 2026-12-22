import Output
import Net

/-! Uniform perturbation bound for the auxiliary register algorithm, independent
of workspace size and the choice of the common intervening unitary. -/
noncomputable section
namespace Abilitesophi.Relative
open Conversion Finset Real
variable {Q : Type} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q]
  [FiniteDimensional ℂ Q] {m : ℕ}

theorem gateDelta (D : Device Q m) (U V : Net.Oracle Q) (x : ArraySpace D.K Q) :
    ‖useGate D (Net.gate U) x - useGate D (Net.gate V) x‖^2 ≤ dist U V ^ 2 * ‖x‖^2 := by
  rw [PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
  apply sum_le_sum
  intro j _
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (Net.distance U V (x j)) 2

theorem askDelta (D : Device Q m) (U V : Net.Oracle Q) (x : Pair (ArraySpace D.K Q)) :
    ‖ask (useGate D (Net.gate U)) x - ask (useGate D (Net.gate V)) x‖ ≤ dist U V * ‖x‖ := by
  let A := useGate D (Net.gate U)
  let B := useGate D (Net.gate V)
  have inv (y : ArraySpace D.K Q) : ‖A.symm y - B.symm y‖^2 ≤ dist U V ^ 2 * ‖y‖^2 := by
    have h : ‖A (B.symm y) - B (B.symm y)‖^2 ≤ dist U V^2 * ‖B.symm y‖^2 :=
      gateDelta D U V (B.symm y)
    rw [B.apply_symm_apply,B.symm.norm_map] at h
    rw [← A.norm_map (A.symm y - B.symm y),map_sub,A.apply_symm_apply,norm_sub_rev]
    exact h
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow,WithLp.prod_norm_sq_eq_of_L2,WithLp.prod_norm_sq_eq_of_L2,mul_add]
  exact add_le_add (gateDelta D U V x.ofLp.1) (inv x.ofLp.2)

theorem bankDelta (D : Device Q m) (s : Dial.Register m) (hs : ‖s‖ = 1)
    (U V : Net.Oracle Q) (j : ℕ) (hj : j ≤ D.T) :
    let A := useGate D (Net.gate U)
    let B := useGate D (Net.gate V)
    (∑ k ∈ range j, ‖out D.U A s k - out D.U B s k‖^2) +
      ‖aux D.U A s j - aux D.U B s j‖^2 ≤ ((j:ℝ)*(√D.T * dist U V))^2 := by
  intro A B
  induction j with
  | zero => simp [aux]
  | succ j ih =>
    specialize ih (by omega)
    let x := aux D.U A s j
    let y := aux D.U B s j
    let R := √(D.T:ℝ) * dist U V
    have hr : 0 ≤ R := by unfold R; positivity
    have h1 : ‖y‖ ≤ √(D.T:ℝ) := by
      have h := conserved D.U B s j
      rw [hs,one_pow,mul_one] at h
      have h₀ : (0:ℝ) ≤ ∑ k ∈ range j, ‖out D.U B s k‖^2 :=
        sum_nonneg fun _ _ => sq_nonneg _
      have ht : (j:ℝ) ≤ D.T := by exact_mod_cast (show j ≤ D.T by omega)
      apply Real.le_sqrt_of_sq_le
      unfold y
      linarith
    have h2 : ‖x-y‖ ≤ j*R := by
      have h₀ : (0:ℝ) ≤ ∑ k ∈ range j, ‖out D.U A s k - out D.U B s k‖^2 :=
        sum_nonneg fun _ _ => sq_nonneg _
      exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
        ((le_add_of_nonneg_left h₀).trans ih)
    have h3 : ‖ask A x - ask B y‖ ≤ ‖x-y‖ + R := by
      have f := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (ask_dist A x y)
      have g : ‖ask A y - ask B y‖ ≤ R := by
        unfold R
        rw [mul_comm]
        exact (askDelta D U V y).trans (mul_le_mul_of_nonneg_left h1 dist_nonneg)
      have tri : ‖ask A x - ask B y‖ ≤ ‖ask A x - ask A y‖ + ‖ask A y - ask B y‖ := by
        simpa only [dist_eq_norm] using dist_triangle (ask A x) (ask A y) (ask B y)
      rw [f] at tri
      exact tri.trans (add_le_add le_rfl g)
    have h4 : ‖out D.U A s j - out D.U B s j‖^2 +
        ‖aux D.U A s (j+1) - aux D.U B s (j+1)‖^2 = ‖ask A x - ask B y‖^2 := by
      have e : ‖step D.U A s x - step D.U B s y‖^2 = ‖ask A x - ask B y‖^2 := by
        rw [step, step, ← map_sub,D.U.norm_map,WithLp.prod_norm_sq_eq_of_L2]
        change ‖s-s‖^2 + ‖ask A x - ask B y‖^2 = _
        simp
      rw [WithLp.prod_norm_sq_eq_of_L2] at e
      exact e
    rw [sum_range_succ, add_assoc, h4, Nat.cast_succ]
    have he : ‖ask A x - ask B y‖^2 ≤ ‖x-y‖^2 + (((j:ℝ)+1)*R)^2 - ((j:ℝ)*R)^2 := by
      linarith only [pow_le_pow_left₀ (norm_nonneg _) h3 2, mul_le_mul_of_nonneg_right h2 hr]
    apply le_trans (add_le_add le_rfl he)
    change (∑ k ∈ range j, ‖out D.U A s k - out D.U B s k‖^2) + _ ≤ (((j:ℝ)+1)*R)^2
    change _ + ‖x-y‖^2 ≤ ((j:ℝ)*R)^2 at ih
    linarith only [ih]

theorem lip_linear (D : Device Q m) (s : Dial.Register m) (hs : ‖s‖ = 1)
    (U V : Net.Oracle Q) :
    dist (output D s (Net.gate U)) (output D s (Net.gate V)) ≤ D.T * dist U V := by
  let A := useGate D (Net.gate U)
  let B := useGate D (Net.gate V)
  have hp : (0:ℝ) < D.T := by exact_mod_cast D.hT
  have hb := bankDelta D s hs U V D.T le_rfl
  dsimp only at hb
  have e : (∑ k ∈ range D.T, ‖out D.U A s k - out D.U B s k‖^2) ≤
       ((D.T:ℝ)*(√D.T * dist U V))^2 := (le_add_of_nonneg_right (sq_nonneg _)).trans hb
  rw [dist_eq_norm, output, output, mean, mean, ← smul_sub, ← sum_sub_distrib, norm_smul,
    norm_inv, Complex.norm_natCast, inv_mul_le_iff₀ hp]
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  apply (sqsum D.T (fun k => out D.U A s k - out D.U B s k)).trans
  apply (mul_le_mul_of_nonneg_left e hp.le).trans_eq
  simp only [mul_pow,Real.sq_sqrt hp.le]
  ring

theorem lip (D : Device Q m) (s : Dial.Register m) (hs : ‖s‖ = 1) (B : ℝ)
    (ht : (D.T:ℝ) < B) (U V : Net.Oracle Q) :
    dist (output D s (Net.gate U)) (output D s (Net.gate V)) ≤ (B+1)^3 * dist U V := by
  apply (lip_linear D s hs U V).trans
  apply mul_le_mul_of_nonneg_right _ dist_nonneg
  have hp : (0:ℝ) < D.T := by exact_mod_cast D.hT
  have bp := hp.trans ht
  calc
    _ ≤ (B+1)^1 := by rw [pow_one]; linarith
    _ ≤ _ := pow_le_pow_right₀ (by linarith : 1 ≤ B+1) (by decide)

end Abilitesophi.Relative
