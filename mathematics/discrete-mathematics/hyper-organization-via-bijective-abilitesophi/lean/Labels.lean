import Joint
import Witness
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Complex label contractions of the real auxiliary vectors. -/
noncomputable section
namespace Abilitesophi.Labels
open Finset Real
open scoped InnerProductSpace

variable {K H : Type} [Fintype K] [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def dir (x : H) := ((‖x‖:ℂ)⁻¹) • x

theorem norm_dir (x : H) : ‖dir x‖ ≤ 1 := by
  rw [dir, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
  rcases eq_or_ne x 0 with h|h
  · simp [h]
  · rw [inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]

theorem norm_lift (x : H) (w : K → ℝ) :
    (∑ k, ‖(w k:ℂ) • dir x‖^2) ≤ ∑ k, w k ^ 2 := by
  apply sum_le_sum
  intro k _
  rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs]
  exact mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ (norm_nonneg _) (norm_dir x))

def read (x y : H) (w b : K → ℝ) : ℂ :=
  ∑ k, ⟪(w k:ℂ) • dir x, (b k:ℂ) • (x-y)⟫_ℂ

theorem contract (x y : H) (w b : K → ℝ) (g c : ℝ)
    (h : ∑ k, w k*b k = g * (‖x‖*c)) :
    read x y w b = (g:ℂ) * c * ((‖x‖:ℂ)^2 - ⟪x,y⟫_ℂ) := by
  by_cases e : x = 0
  · simp [e,read,dir]
  have nz : (‖x‖:ℂ) ≠ 0 := by exact_mod_cast (norm_ne_zero_iff.mpr e)
  have coeff : (∑ k, (w k:ℂ)*(b k:ℂ)) = (g:ℂ)*(‖x‖* (c:ℂ)) := by
    exact_mod_cast h
  unfold read
  simp only [inner_smul_left,inner_smul_right,Complex.conj_ofReal]
  simp_rw [← mul_assoc]
  simp_rw [mul_comm (↑(b _) : ℂ) (↑(w _) : ℂ)]
  rw [← sum_mul, coeff]
  rw [dir, inner_smul_left, map_inv₀, Complex.conj_ofReal, inner_sub_right,
      inner_self_eq_norm_sq_to_K]
  field_simp
  rfl

theorem both (x y : H) (w b v a : K → ℝ) (g c : ℝ)
    (h : ∑ k, w k*b k = g * (‖x‖*c))
    (h' : ∑ k, v k*a k = g * (‖y‖*c)) :
    read x y w b - (starRingEnd ℂ) (read y x v a) = (↑(g * c * (‖x‖^2 - ‖y‖^2)) : ℂ) := by
  rw [contract x y w b g c h, contract y x v a g c h']
  simp only [map_mul, map_sub, map_pow,
    Complex.conj_ofReal, inner_conj_symm]
  push_cast
  ring

theorem entropy_read (x y : H) (w b v a : K → ℝ) (g : ℝ)
    (h : ∑ k, w k*b k = g * (‖x‖*Witness.L (‖x‖^2) (‖y‖^2)))
    (h' : ∑ k, v k*a k = g * (‖y‖*Witness.L (‖y‖^2) (‖x‖^2))) :
    read x y w b - (starRingEnd ℂ) (read y x v a) =
      (↑(g * (‖x‖^2 * log (‖x‖^2) - ‖y‖^2 * log (‖y‖^2))) : ℂ) := by
  rw [Witness.L_symm (‖y‖^2)] at h'
  rw [both x y w b v a g _ h h', mul_assoc, mul_comm (Witness.L _ _), Witness.L_identity]

theorem total {J : Type} [Fintype J] (x y : J → H)
    (w v : J → K → ℝ) (a b : K → ℝ) (g : ℝ)
    (h : ∀ j, ∑ k, w j k*b k = g * (‖x j‖*Witness.L (‖x j‖^2) (‖y j‖^2)))
    (h' : ∀ j, ∑ k, v j k*a k = g * (‖y j‖*Witness.L (‖y j‖^2) (‖x j‖^2))) :
    (∑ j, (read (x j) (y j) (w j) b - (starRingEnd ℂ) (read (y j) (x j) (v j) a))) =
      (↑(g * ((∑ j, ‖x j‖^2 * log (‖x j‖^2)) - ∑ j, ‖y j‖^2 * log (‖y j‖^2))) : ℂ) := by
  rw [← Finset.sum_sub_distrib, Finset.mul_sum, Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun j _ => entropy_read _ _ _ _ _ _ g (h j) (h' j)

open Abilitesophi.Assembly

theorem finite_entropy {I J : Type} [Fintype I] [Fintype J] [DecidableEq J]
    (x : I → J → H) {r : ℝ} (hr : 0 < r) :
    let Z := fun i => fieldAt (fun j => ‖x i j‖) (fun j => norm_nonneg (x i j))
    ∃ (B : I → Idx I J → ℝ) (W : I → J → Idx I J → ℝ),
    (∀ i, ∑ k, B i k ^ 2 = 1) ∧
    (∀ i j, ∑ k, ‖(W i j k:ℂ) • dir (x i j)‖^2 ≤
      (‖x i j‖ * (1 + log (‖x i j‖ ^ 2))) ^ 2 +
      ‖Radial.U (norm_nonneg (x i j))‖^2/r) ∧
    (∀ i l, (∑ j, (read (x i j) (x l j) (W i j) (B l) -
             (starRingEnd ℂ) (read (x l j) (x i j) (W l j) (B i)))) =
      (↑(exp (-(r/2)*‖Z i - Z l‖^2) *
      ((∑ j, ‖x i j‖^2 * log (‖x i j‖^2)) - ∑ j, ‖x l j‖^2 * log (‖x l j‖^2))) : ℂ)) := by
  intro Z
  obtain ⟨B,W,hb,hw,hp⟩ := entropy_family (fun i j => ‖x i j‖)
      (fun _ _ => norm_nonneg _) hr
  refine ⟨B, W, hb, ?_, ?_⟩
  · intro i j
    exact (norm_lift (x i j) (W i j)).trans_eq (hw i j)
  · intro i l
    apply total
    · exact hp i l
    · rw [norm_sub_rev (Z i) (Z l)]
      exact hp l i

def coeff (x y : H) : ℝ := if ‖x‖^2 = ‖y‖^2 then 0 else
    ‖Radial.Phi (norm_nonneg x) - Radial.Phi (norm_nonneg y)‖^2 / (‖x‖^2 - ‖y‖^2)

omit [InnerProductSpace ℂ H] in
theorem anti (x y : H) : coeff y x = -coeff x y := by
  unfold coeff
  rw [norm_sub_rev (Radial.Phi (norm_nonneg y))]
  by_cases h : ‖x‖^2 = ‖y‖^2
  · simp [h]
  · simp only [h, Ne.symm h, ite_false]
    rw [← neg_sub (‖x‖^2), div_neg]

omit [InnerProductSpace ℂ H] in
theorem coeff_gap (x y : H) :
    coeff x y * (‖x‖^2 - ‖y‖^2) =
    ‖Radial.Phi (norm_nonneg x) - Radial.Phi (norm_nonneg y)‖^2 := by
  unfold coeff
  split
  next h =>
    have e : ‖x‖ = ‖y‖ := by nlinarith [norm_nonneg x, norm_nonneg y]
    have eq : Radial.Phi (norm_nonneg x) = Radial.Phi (norm_nonneg y) := by
      congr 1
    simp [eq]
  next h => rw [div_mul_cancel₀ _ (sub_ne_zero.mpr h)]

theorem setup_read (x y : H) (w b v a : K → ℝ) (g : ℝ)
    (h : ∑ k, w k*b k = g * (‖x‖*coeff x y))
    (h' : ∑ k, v k*a k = g * (‖y‖*coeff y x)) :
    read x y w b + (starRingEnd ℂ) (read y x v a) =
      (↑(g * ‖Radial.Phi (norm_nonneg x) - Radial.Phi (norm_nonneg y)‖^2) : ℂ) := by
  rw [contract x y w b g _ h, contract y x v a g _ h', anti x y, ← coeff_gap x y]
  simp only [map_mul, map_sub, map_pow, Complex.conj_ofReal, inner_conj_symm,
    Complex.ofReal_neg, map_neg]
  push_cast
  ring

theorem finite_setup {I J : Type} [Fintype I] [Fintype J] [DecidableEq J]
    (x : I → J → H) {r : ℝ} (hr : 0 < r) :
    let Z := fun i => fieldAt (fun j => ‖x i j‖) (fun j => norm_nonneg (x i j))
    ∃ (B : I → Idx I J → ℝ) (W : I → J → Idx I J → ℝ),
    (∀ i, ∑ k, B i k ^ 2 = 1) ∧
    (∀ i j, ∑ k, ‖(W i j k:ℂ) • dir (x i j)‖^2 ≤
      ‖Radial.V (norm_nonneg (x i j))‖^2/r) ∧
    (∀ i l, (∑ j, (read (x i j) (x l j) (W i j) (B l) +
             (starRingEnd ℂ) (read (x l j) (x i j) (W l j) (B i)))) =
      (↑(exp (-(r/2)*‖Z i - Z l‖^2) * ‖Z i - Z l‖^2) : ℂ)) := by
  intro Z
  obtain ⟨B,W,hb,hw,hp⟩ := setup_family (fun i j => ‖x i j‖)
      (fun _ _ => norm_nonneg _) hr
  refine ⟨B, W, hb, ?_, ?_⟩
  · intro i j
    exact (norm_lift (x i j) (W i j)).trans_eq (hw i j)
  · intro i l
    let g := exp (-(r/2)*‖Z i - Z l‖^2)
    have e : ‖Z i - Z l‖^2 = ∑ j,
        ‖Radial.Phi (norm_nonneg (x i j)) - Radial.Phi (norm_nonneg (x l j))‖^2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      rfl
    change _ = (↑(g * ‖Z i - Z l‖^2) : ℂ)
    rw [e,Finset.mul_sum,Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun j _ => setup_read _ _ _ _ _ _ g (hp i l j) ?_
    unfold g
    rw [norm_sub_rev (Z i) (Z l)]
    exact hp l i j

end Abilitesophi.Labels
