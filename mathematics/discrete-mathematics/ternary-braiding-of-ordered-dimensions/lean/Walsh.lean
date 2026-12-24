import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! The finite real Walsh matrix, over complex amplitudes, and diagonal phase gates. -/

noncomputable section
open scoped ComplexConjugate
namespace Thread

def signBit (r c : Bool) : ℂ := if r && c then -1 else 1

theorem signBit_comm (r c : Bool) : signBit r c = signBit c r := by
  cases r <;> cases c <;> rfl

@[simp] theorem conj_signBit (r c : Bool) : conj (signBit r c) = signBit r c := by
  cases r <;> cases c <;> simp [signBit]

variable {ι : Type*} [Fintype ι]

def walshChar (w c : ι → Bool) : ℂ := ∏ i, signBit (w i) (c i)

theorem walshChar_comm (w c : ι → Bool) : walshChar w c = walshChar c w := by
  unfold walshChar
  exact Finset.prod_congr rfl (fun i _ => signBit_comm _ _)

@[simp] theorem conj_walshChar (w c : ι → Bool) : conj (walshChar w c) = walshChar w c := by
  simp [walshChar]

theorem walsh_orthogonality [DecidableEq ι] (w v : ι → Bool) :
    ∑ c, walshChar w c * walshChar v c =
      if w = v then (Fintype.card (ι → Bool) : ℂ) else 0 := by
  classical
  unfold walshChar
  simp_rw [← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (i : ι) (b : Bool) => signBit (w i) b * signBit (v i) b)]
  split_ifs with h
  · subst v
    have he (b : Bool) : (∑ c : Bool, signBit b c * signBit b c) = 2 := by
      cases b <;> norm_num [Fintype.sum_bool, signBit]
    simp only [he]
    simp
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    generalize w i = b at *
    generalize v i = d at *
    cases b <;> cases d <;> first | contradiction | norm_num [Fintype.sum_bool, signBit]

variable [DecidableEq ι]

def rawWalsh (f : (ι → Bool) → ℂ) (w : ι → Bool) : ℂ :=
  ∑ c, walshChar w c * f c

theorem rawWalsh_twice (f : (ι → Bool) → ℂ) (w : ι → Bool) :
    rawWalsh (rawWalsh f) w = (Fintype.card (ι → Bool) : ℂ) * f w := by
  classical
  unfold rawWalsh
  simp_rw [Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul]
  have h (c : ι → Bool) : (∑ v, walshChar w v * walshChar v c) =
      if w = c then (Fintype.card (ι → Bool) : ℂ) else 0 := by
    simpa only [fun v => walshChar_comm v c] using walsh_orthogonality w c
  simp [h]

theorem rawWalsh_selfAdjoint (f g : (ι → Bool) → ℂ) :
    (∑ w, rawWalsh f w * conj (g w)) = ∑ c, f c * conj (rawWalsh g c) := by
  unfold rawWalsh
  simp only [Finset.sum_mul, map_sum, map_mul, Finset.mul_sum, conj_walshChar]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun c _ => Finset.sum_congr rfl (fun w _ => ?_))
  rw [walshChar_comm w c]
  ring

def walshScale (ι : Type*) [Fintype ι] [DecidableEq ι] : ℂ := ((Real.sqrt (Fintype.card (ι → Bool)) : ℝ) : ℂ)⁻¹

theorem walshScale_sq (ι : Type*) [Fintype ι] [DecidableEq ι] :
    walshScale ι * walshScale ι * (Fintype.card (ι → Bool) : ℂ) = 1 := by
  unfold walshScale
  rw [← mul_inv, ← sq, ← Complex.ofReal_pow, Real.sq_sqrt (by positivity)]
  simp

@[simp] theorem conj_walshScale (ι : Type*) [Fintype ι] [DecidableEq ι] :
    conj (walshScale ι) = walshScale ι := by simp [walshScale]

def walsh (f : (ι → Bool) → ℂ) (w : ι → Bool) : ℂ :=
  walshScale ι * rawWalsh f w

theorem rawWalsh_mul (z : ℂ) (f : (ι → Bool) → ℂ) (w : ι → Bool) :
    rawWalsh (fun c => z * f c) w = z * rawWalsh f w := by
  unfold rawWalsh
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun c _ => mul_left_comm _ _ _)

@[simp] theorem walsh_twice (f : (ι → Bool) → ℂ) : walsh (walsh f) = f := by
  funext w
  change walshScale ι * rawWalsh (fun c => walshScale ι * rawWalsh f c) w = _
  rw [rawWalsh_mul, rawWalsh_twice, ← mul_assoc, ← mul_assoc, walshScale_sq, one_mul]

theorem walsh_injective : Function.Injective (walsh (ι := ι)) :=
  Function.LeftInverse.injective walsh_twice

theorem walsh_selfAdjoint (f g : (ι → Bool) → ℂ) :
    (∑ w, walsh f w * conj (g w)) = ∑ c, f c * conj (walsh g c) := by
  simp only [walsh, map_mul, conj_walshScale, mul_assoc]
  rw [← Finset.mul_sum, rawWalsh_selfAdjoint, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun c _ => mul_left_comm _ _ _)

theorem walsh_norm (f : (ι → Bool) → ℂ) :
    ∑ c, ‖walsh f c‖ ^ 2 = ∑ c, ‖f c‖ ^ 2 := by
  have h := walsh_selfAdjoint f (walsh f)
  rw [walsh_twice] at h
  apply Complex.ofReal_injective
  simpa only [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_sum] using h

@[simp] theorem walsh_zero : walsh (ι := ι) 0 = 0 := by
  funext c
  simp [walsh, rawWalsh]

theorem walsh_mul (z : ℂ) (f : (ι → Bool) → ℂ) :
    walsh (fun c => z * f c) = fun c => z * walsh f c := by
  funext c
  rw [walsh, rawWalsh_mul, walsh]
  ring

theorem walsh_add (f g : (ι → Bool) → ℂ) :
    walsh (f + g) = walsh f + walsh g := by
  funext c
  simp [walsh, rawWalsh, mul_add, Finset.sum_add_distrib]

theorem walsh_continuous : Continuous (walsh (ι := ι)) := by
  unfold walsh rawWalsh
  fun_prop

def walshGate (d f : (ι → Bool) → ℂ) : (ι → Bool) → ℂ :=
  walsh (fun w => d w * walsh f w)

theorem walshGate_spec (d f : (ι → Bool) → ℂ) (w : ι → Bool) :
    walsh (walshGate d f) w = d w * walsh f w := by
  simp [walshGate]

theorem walshGate_comp (d e f : (ι → Bool) → ℂ) :
    walshGate d (walshGate e f) = walshGate (fun w => d w * e w) f := by
  apply walsh_injective
  funext w
  simp only [walshGate_spec, mul_assoc]

theorem walshGate_comm (d e f : (ι → Bool) → ℂ) :
    walshGate d (walshGate e f) = walshGate e (walshGate d f) := by
  rw [walshGate_comp, walshGate_comp]
  simp_rw [fun w => mul_comm (d w) (e w)]

theorem walshGate_inverse (d f : (ι → Bool) → ℂ) (hd : ∀ w, ‖d w‖ = 1) :
    walshGate (fun w => conj (d w)) (walshGate d f) = f := by
  apply walsh_injective
  funext w
  simp only [walshGate_spec]
  rw [← mul_assoc, mul_comm (conj _), Complex.mul_conj, Complex.normSq_eq_norm_sq, hd]
  simp

theorem walshGate_norm (d f : (ι → Bool) → ℂ) (hd : ∀ w, ‖d w‖ = 1) :
    ∑ c, ‖walshGate d f c‖ ^ 2 = ∑ c, ‖f c‖ ^ 2 := by
  unfold walshGate
  rw [walsh_norm]
  simp only [norm_mul, hd, one_mul]
  exact walsh_norm f

end Thread
