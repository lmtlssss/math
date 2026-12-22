import Average
import DialRobust
import Mathlib.Algebra.Order.Chebyshev

noncomputable section
namespace Abilitesophi.Relative
open Conversion Real Finset
open scoped InnerProductSpace
variable {I H Q : Type} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] {n m : ℕ}

def mean (T : ℕ) (v : ℕ → H) := ((T:ℂ)⁻¹) • ∑ j ∈ range T, v j

omit [InnerProductSpace ℂ H] in
theorem sqsum (T : ℕ) (v : ℕ → H) :
    ‖∑ j ∈ range T, v j‖^2 ≤ (T:ℝ) * ∑ j ∈ range T, ‖v j‖^2 := by
  apply (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le (range T) (fun j => v j)) 2).trans
  simpa using (sq_sum_le_card_mul_sum_sq (s:=range T) (f:=fun j => ‖v j‖))

theorem compress (T : ℕ) (ht : 0 < T) (v : ℕ → H) (t : H) (c : Pair Q)
    (h : ‖normalized (bank T v c) - normalized (bank T (fun _ => t) 0)‖ ≤ 3/100) :
    ‖mean T v - t‖ ≤ 3/100 := by
  have tn : (0:ℝ) < T := by positivity
  have e : mean T v - t = ((T:ℂ)⁻¹) • ∑ j ∈ range T, (v j - t) := by
    rw [sum_sub_distrib,smul_sub, sum_const,card_range, ← Nat.cast_smul_eq_nsmul ℂ,
      inv_smul_smul₀ (by exact_mod_cast ht.ne' : (T:ℂ) ≠ 0)]
    rfl
  rw [normalized, normalized, ← smul_sub, norm_smul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _)] at h
  have h' := pow_le_pow_left₀ (by positivity) h 2
  rw [mul_pow,inv_pow,Real.sq_sqrt tn.le,bank_dist,inv_mul_le_iff₀ tn] at h'
  rw [e,norm_smul,norm_inv,Complex.norm_natCast]
  apply (sq_le_sq₀ (by positivity) (by norm_num : (0:ℝ) ≤ 3/100)).mp
  rw [mul_pow,inv_pow,inv_mul_le_iff₀ (by positivity)]
  apply (sqsum T (fun j => v j-t)).trans
  have a : ∑ j ∈ range T, ‖v j - t‖^2 ≤ T * (3/100:ℝ)^2 := by
    linarith [sq_nonneg ‖c - 0‖]
  exact (mul_le_mul_of_nonneg_left a tn.le).trans_eq (by ring)

variable [FiniteDimensional ℂ H]

structure Device (Q : Type) [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] (m : ℕ) where
  K : Type
  [fk : Fintype K]
  T : ℕ
  hT : 0 < T
  U : Joint (Dial.Register m) (ArraySpace K Q) ≃ₗᵢ[ℂ] Joint (Dial.Register m) (ArraySpace K Q)

attribute [instance] Device.fk

def useGate (D : Device Q m) (O : Q ≃ₗᵢ[ℂ] Q) : ArraySpace D.K Q ≃ₗᵢ[ℂ] ArraySpace D.K Q :=
  LinearIsometryEquiv.piLpCongrRight 2 (fun _ => O)

def output (D : Device Q m) (s : Dial.Register m) (O : Q ≃ₗᵢ[ℂ] Q) :
    Dial.Register m := mean D.T (out D.U (useGate D O) s)

def frequencies (m : ℕ) (A : ℝ) : Fin m → ℝ := fun j => 2*π*(j.val:ℝ)/A
def limit (n : ℕ) (t : ℝ) := 5000 * (18 * √(n*t) + 16*t*log n + 3) + 2

theorem prepare_finite [Fintype I] (O : Family I (Reg n H)) (s : Reg n H) (hs : ‖s‖ = 1)
    (hn : 2 ≤ (n:ℝ)) {A : ℝ} (ha : 0 < A) (hm : 0 < m) :
    let u := frequencies m A
    ∃ D : Device (Reg n H) m, (D.T:ℝ) < limit n (2*π*m/A) ∧
      ∀ i, ‖output D (target 0 u) (O i) - target (S (column O s) i) u‖ ≤ 3/100 := by
  intro u
  have ht : 0 < 2*π*m/A := by positivity
  have hull (k : Fin m) : u k ≤ 2*π*m/A := by
    unfold u frequencies
    gcongr
    exact k.isLt.le
  have g := full_gram O s hs hn _ ht u hm (by intro k; unfold u frequencies; positivity) hull
  let T := fun i => target (S (column O s) i) u
  have hlog := Gram.half_log n hn
  have hl : 0 < log n := by linarith
  obtain ⟨K,fin,U,p,hp,hp',hx⟩ := g.realize (by positivity) (fun _ => target 0 u) T
    (fun _ => target_unit 0 u hm) (by
      intro i l
      rw [inner_self_eq_norm_sq_to_K,target_unit 0 u hm]
      simp [T])
  refine ⟨⟨K,p,hp,U⟩,hp',fun i => ?_⟩
  exact compress p hp _ _ _ (hx i).2

end Abilitesophi.Relative
