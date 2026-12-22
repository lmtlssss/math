import Uniform
import NetLip

noncomputable section
namespace Abilitesophi.Relative
open Real Conversion Finset
open scoped InnerProductSpace
variable {H Q : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] {n m : ℕ}

def weight (hm : 0 < m) (D : Device Q m) (w : Dial.Register m)
    (O : Q ≃ₗᵢ[ℂ] Q) (k : Fin m) :=
  (D.T:ℝ)⁻¹ * ∑ j ∈ range D.T, ‖Dial.unit hm (out D.U (useGate D O) w j) k‖^2

def leftover (D : Device Q m) (w : Dial.Register m) (O : Q ≃ₗᵢ[ℂ] Q) :=
  (D.T:ℝ)⁻¹ * ‖aux D.U (useGate D O) w D.T‖^2

theorem sum_weights (hm : 0 < m) (D : Device Q m) (w : Dial.Register m) (hw : ‖w‖ = 1)
    (O : Q ≃ₗᵢ[ℂ] Q) :
    (∑ k, weight hm D w O k) + leftover D w O = 1 := by
  unfold weight leftover
  rw [← mul_sum,sum_comm,← mul_add]
  have e (j : ℕ) : (∑ k, ‖Dial.unit hm (out D.U (useGate D O) w j) k‖^2) =
      ‖out D.U (useGate D O) w j‖^2 := by
    rw [← PiLp.norm_sq_eq_of_L2,LinearIsometryEquiv.norm_map]
  simp_rw [e]
  rw [conserved,hw,one_pow,mul_one,inv_mul_cancel₀ (Nat.cast_ne_zero.mpr D.hT.ne')]

theorem dominates_mean (hm : 0 < m) (D : Device Q m) (w : Dial.Register m)
    (O : Q ≃ₗᵢ[ℂ] Q) (k : Fin m) :
    ‖Dial.unit hm (output D w O) k‖^2 ≤ weight hm D w O k := by
  let v := fun j => Dial.unit hm (out D.U (useGate D O) w j) k
  have he : Dial.unit hm (output D w O) k =
      ((D.T:ℂ)⁻¹) * ∑ j ∈ range D.T, v j := by
    unfold output mean v
    rw [map_smul,map_sum,PiLp.smul_apply]
    change ((D.T:ℂ)⁻¹) * ((PiLp.proj 2 (fun _ : Fin m => ℂ) k : Dial.Register m →L[ℂ] ℂ) _) = _
    rw [map_sum]
    rfl
  have ht : 0 < (D.T:ℝ) := by exact_mod_cast D.hT
  rw [he,norm_mul,norm_inv,Complex.norm_natCast,mul_pow,inv_pow]
  apply (mul_le_mul_of_nonneg_left (sqsum D.T v) (by positivity)).trans_eq
  rw [sq,← mul_assoc,mul_inv_rev, mul_assoc _ _ (D.T:ℝ), inv_mul_cancel₀ ht.ne', mul_one]
  rfl

variable [FiniteDimensional ℂ H]

theorem estimate (s : Reg n H) (hs : ‖s‖ = 1) (hn : 2 ≤ (n:ℝ))
    {ε : ℝ} (he : 0 < ε) (he' : ε ≤ 1/32) :
    ∃ (m : ℕ) (hm : 0 < m) (D : Device (Reg n H) m) (w : Dial.Register m),
      ‖w‖ = 1 ∧ (D.T:ℝ) < limit n (2*π*m/(4*log n)) ∧
      2*π*m/(4*log n) ≤ 88*π/(ε*log 2) ∧
      ∀ O : Reg n H ≃ₗᵢ[ℂ] Reg n H,
        (∑ k, weight hm D w O k) + leftover D w O = 1 ∧
        (2:ℝ)/3 ≤ ∑ k ∈ (univ : Finset (Fin m)).filter
        (fun k => |Dial.estimate m (4*log n) k.val / log 2 - entropyOf (O s) / log 2| ≤ ε),
        weight hm D w O k := by
  have h₂ : 0 < log 2 := log_pos (by norm_num)
  have h₃ := log_le_log (show (0:ℝ) < 2 by norm_num) hn
  have ha : 0 < 4*log n := by linarith
  have he₁ : ε*log 2 ≤ 4*log n := by nlinarith
  obtain ⟨m,hm,_,budget,t⟩ := Dial.allocate ha (mul_pos he h₂) he₁
  obtain ⟨D,hD,h⟩ := uniform_prepare s hs hn ha hm lip
  let u := frequencies m (4*log n)
  let w := target 0 u
  have hw : ‖w‖ = 1 := target_unit _ _ hm
  refine ⟨m,hm,D,w,hw,hD,t,fun O => ⟨sum_weights hm D w hw O,?_⟩⟩
  let S := entropyOf (O s)
  obtain ⟨lo,hi⟩ := entropy_range hn (O s) ((O.norm_map s).trans hs)
  have e : target S u = Dial.vector m (Dial.phi m (m*S/(4*log n))) := by
    ext k : 1
    exact Dial.phase_eq hm ha S k.val
  have b : ‖output D w O - Dial.vector m (Dial.phi m (m*S/(4*log n)))‖ ≤ 6/100 := by
    rw [← e]
    exact h O
  have a := Dial.phase_robust hm ha lo (by linarith) budget (output D w O) b
  simp_rw [← sub_div,abs_div,abs_of_pos h₂,div_le_iff₀ h₂]
  exact a.trans (sum_le_sum fun k _ => dominates_mean hm D w O k)

end Abilitesophi.Relative
