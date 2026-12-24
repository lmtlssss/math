import Trace
import Bridge
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential

/-! # Matrix entries, parity and the exponential form of the contact coin -/

noncomputable section
open Finset
open scoped ComplexConjugate Matrix
namespace Thread

section Trace

variable {α : Type} [Fintype α] [DecidableEq α]

/-- The entries of the reduced density matrix, including all off-diagonal entries. -/
theorem lost_density (ι κ : Type) [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    [Nonempty κ] (x y : ι → α) (c d : ι → Bool) :
    (∑ u : (κ → α) × (κ → Bool), lostSlice ι u x c * conj (lostSlice ι u y d)) =
      (∑ a : α, ∑ b : Bool, startAt ι a b x c * conj (startAt ι a b y d)) /
        (2 * (Fintype.card α : ℂ)) := by
  symm
  rw [← Fintype.sum_prod_type' (fun a b => startAt ι a b x c * conj (startAt ι a b y d)),
      Finset.sum_div]
  refine Fintype.sum_of_injective (diagonal (α := α) κ) (diagonal_injective κ α) _ _ ?_ ?_
  · intro u hu
    simp [lostSlice_off ι u hu]
  · rintro ⟨a,b⟩
    have hu : uniformAmp α * conj (uniformAmp α) = (2 * (Fintype.card α : ℂ))⁻¹ := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, uniformAmp_sq]
      push_cast
      rfl
    simp only [lostSlice_on, Pi.smul_apply, smul_eq_mul, map_mul]
    rw [div_eq_mul_inv, ← hu]
    ring

end Trace

section GHZ

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- False selects the plus state, true the minus state. -/
def ghz (ι : Type) [Fintype ι] [DecidableEq ι] (minus : Bool) (c : ι → Bool) : ℂ :=
  (↑(Real.sqrt 2) : ℂ)⁻¹ *
  ((if c = (fun _ => true) then 1 else 0) +
   (if minus then -1 else 1) * (if c = (fun _ => false) then 1 else 0))

theorem ghz_walsh (minus : Bool) (w : ι → Bool) :
    walsh (ghz ι minus) w = walshScale ι * (↑(Real.sqrt 2) : ℂ)⁻¹ *
      ((-1 : ℂ) ^ weight univ w + (if minus then -1 else 1)) := by
  rw [walsh]
  unfold ghz
  rw [rawWalsh_mul, rawWalsh]
  simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, mul_one,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Bool.false_eq_true, ite_false, walshChar, signs_on_const]
  cases minus <;> norm_num <;> ring

theorem ghz_support (minus : Bool) (w : ι → Bool) :
    walsh (ghz ι minus) w ≠ 0 ↔ minus = decide (Odd (weight univ w)) := by
  have hs : walshScale ι ≠ 0 := by
    intro h
    have h1 := walshScale_sq ι
    simp [h] at h1
  have hr : (↑(Real.sqrt 2) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  rw [ghz_walsh]
  rcases Nat.even_or_odd (weight univ w) with he | ho
  · cases minus <;> norm_num [he.neg_one_pow, hs, hr, Nat.not_odd_iff_even.mpr he, he]
  · cases minus <;> norm_num [ho.neg_one_pow, hs, hr, ho]

theorem ghz_norm (ι : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι] (minus : Bool) :
    (∑ c, ‖ghz ι minus c‖ ^ 2) = 1 := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  let emb : Bool → (ι → Bool) := fun b _ => b
  have hinj : Function.Injective emb := fun _ _ h => congrFun h i
  have hf (c) (hc : c ∉ Set.range emb) : ‖ghz ι minus c‖ ^ 2 = 0 := by
    have h1 : c ≠ (fun _ => true) := fun e => hc ⟨true,e.symm⟩
    have h0 : c ≠ (fun _ => false) := fun e => hc ⟨false,e.symm⟩
    simp [ghz,h1,h0]
  have hg (b : Bool) : (1 / 2 : ℝ) = ‖ghz ι minus (emb b)‖ ^ 2 := by
    have he : (fun _ : ι => false) ≠ (fun _ : ι => true) := by
      intro h
      exact Bool.false_ne_true (congrFun h i)
    cases b <;> cases minus <;> simp [emb, ghz, he, Ne.symm he]
  rw [← Fintype.sum_of_injective emb hinj (fun _ => 1 / 2) _ hf hg]
  norm_num [Fintype.sum_bool]

theorem intact_factor {α : Type} [Fintype α] [Nonempty ι] (a : α) (c : ι → Bool) :
    intact ι α (fun _ => a) c =
      (↑(Real.sqrt (Fintype.card α : ℝ)) : ℂ)⁻¹ * ghz ι false c := by
  have h : ((fun _ : ι => a),c) ∈ Set.range (diagonal ι) ↔
      c = (fun _ => true) ∨ c = (fun _ => false) := by
    constructor
    · rintro ⟨⟨_,b⟩,hh⟩
      have hc : c = (fun _ => b) := (congrArg Prod.snd hh).symm
      cases b <;> simp [hc]
    · rintro (rfl|rfl)
      · exact ⟨(a,true),rfl⟩
      · exact ⟨(a,false),rfl⟩
  have ht : (fun _ : ι => false) ≠ (fun _ : ι => true) := by
    intro e
    exact Bool.false_ne_true (congrFun e (Classical.choice ‹Nonempty ι›))
  have hu : uniformAmp α = (↑(Real.sqrt (Fintype.card α : ℝ)) : ℂ)⁻¹ *
      (↑(Real.sqrt 2) : ℂ)⁻¹ := by
    rw [uniformAmp, Real.sqrt_mul (by norm_num), Complex.ofReal_mul, mul_inv_rev]
  rw [intact, ghz]
  by_cases h1 : c = (fun _ => true)
  · subst c
    simp [h, hu, Ne.symm ht]
  by_cases h0 : c = (fun _ => false)
  · subst c
    simp [h, hu, ht]
  simp [h, h1, h0]

/-- Swapping L and R as the first column changes each Walsh row by a sign.
    The same diagonal phases specify the same contact gate. -/
theorem walsh_direction_convention (d f : (ι → Bool) → ℂ) (w : ι → Bool) :
    walsh (fun c => walshGate d f (flipSet univ c)) w =
      d w * walsh (fun c => f (flipSet univ c)) w := by
  rw [walsh_flipSet, walsh_flipSet, walshGate_spec, mul_left_comm]

end GHZ

section Exponential

variable {ι α : Type} [Fintype ι] [DecidableEq ι] [DecidableEq α]

/-- Tensor product of the direction flip on every label. -/
def flipMatrix (ι : Type) [Fintype ι] [DecidableEq ι] :
    Matrix (ι → Bool) (ι → Bool) ℂ :=
  Matrix.of fun c d => if d = flipSet univ c then 1 else 0

theorem flipMatrix_action (f : (ι → Bool) → ℂ) :
    flipMatrix ι *ᵥ f = fun c => f (flipSet univ c) := by
  funext c
  simp [Matrix.mulVec, dotProduct, flipMatrix]

private def hMatrix (ι : Type) [Fintype ι] [DecidableEq ι] :
    Matrix (ι → Bool) (ι → Bool) ℂ :=
  Matrix.of fun w c => walshScale ι * walshChar w c

private theorem hMatrix_action (f : (ι → Bool) → ℂ) : hMatrix ι *ᵥ f = walsh f := by
  funext w
  simp only [Matrix.mulVec, dotProduct, hMatrix, Matrix.of_apply, walsh, rawWalsh,
    Finset.mul_sum, mul_assoc]

private theorem flip_semiconj (ι : Type) [Fintype ι] [DecidableEq ι] (z : ℂ) :
    SemiconjBy (hMatrix ι) (z • flipMatrix ι)
      (Matrix.diagonal (fun w : ι → Bool => z * (-1 : ℂ) ^ weight univ w)) := by
  unfold SemiconjBy
  apply Matrix.mulVec_injective
  funext f w
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.smul_mulVec,
    flipMatrix_action, hMatrix_action, hMatrix_action, Matrix.mulVec_diagonal]
  change walsh (fun c => z * f (flipSet univ c)) w = _
  simp only [walsh_mul]
  rw [walsh_flipSet, mul_assoc]

set_option backward.isDefEq.respectTransparency false in
open scoped Matrix.Norms.Operator in
private theorem flip_exp (z : ℂ) (f : (ι → Bool) → ℂ) (w : ι → Bool) :
    walsh (NormedSpace.exp (z • flipMatrix ι) *ᵥ f) w =
      Complex.exp (z * (-1 : ℂ) ^ weight univ w) * walsh f w := by
  have h := (flip_semiconj ι z).exp_right
  unfold SemiconjBy at h
  rw [Matrix.exp_diagonal] at h
  rw [← hMatrix_action, Matrix.mulVec_mulVec, h, ← Matrix.mulVec_mulVec,
    Matrix.mulVec_diagonal, Pi.coe_exp, ← Complex.exp_eq_exp_ℂ, hMatrix_action]

/-- Equation (5), with the standard matrix exponential, on every coin vector. -/
theorem coin_exponential {n : ℕ} (hn : 3 ≤ n) (hcard : Fintype.card ι = n)
    (a : α) (f : (ι → Bool) → ℂ) :
    coin n 2 (fun _ : ι => a) f =
      Complex.exp (-(Real.pi / 4 * Complex.I)) •
        (NormedSpace.exp ((Real.pi / 4 * Complex.I) • flipMatrix ι) *ᵥ f) := by
  apply walsh_injective
  funext w
  rw [coin_spec, coinPhase_full hn hcard]
  change phase n 2 n (weight univ w) * walsh f w =
    walsh (fun c => Complex.exp (-(Real.pi / 4 * Complex.I)) *
      (NormedSpace.exp ((Real.pi / 4 * Complex.I) • flipMatrix ι) *ᵥ f) c) w
  simp only [walsh_mul]
  rw [flip_exp, ← mul_assoc, ← Complex.exp_add]
  rcases Nat.even_or_odd (weight univ w) with he | ho
  · rw [phase_even n 2 _ hn he, he.neg_one_pow, mul_one, neg_add_cancel, Complex.exp_zero]
  · rw [phase_odd n _ hn ho, ho.neg_one_pow,
      show -(Real.pi / 4 * Complex.I) + Real.pi / 4 * Complex.I * -1 =
        -Real.pi / 2 * Complex.I by ring, Complex.exp_neg_pi_div_two_mul_I]

end Exponential

end Thread
