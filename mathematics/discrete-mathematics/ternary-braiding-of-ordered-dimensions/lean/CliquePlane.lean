import CutMode

/-! The rotating-frame action on the uniform bright launch, the transverse
direction at the marked vertex, and the symmetric entrance mode. -/
noncomputable section
namespace Thread.Clique
open Finset Complex

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {K F : E →L[ℂ] E} {n : ℕ} {e : Fin n → E} {a : Fin 3 → E} {w : Fin n}

def uniform (e : Fin n → E) : E :=
  (↑(Real.sqrt ↑n) : ℂ)⁻¹ • ∑ i, e i

def transverse (e : Fin n → E) (w : Fin n) : E :=
  (↑(Real.sqrt (↑n - 1)) : ℂ)⁻¹ • ((↑(Real.sqrt ↑n) : ℂ) • e w - uniform e)

/-- Each bright vertex connects to all the others and to all three entrances.
The mark has weight n. Subtracting (n − 1)I changes the complete-graph
part from J − I to J − nI. -/
def coreColumn (e : Fin n → E) (a : Fin 3 → E) (w i : Fin n) : E :=
  (∑ j, e j) - (n : ℂ) • e i + (if i = w then (n : ℂ) • e i else 0) + ∑ j, a j

theorem coreColumn_edges (e : Fin n → E) (a : Fin 3 → E) (w i : Fin n) :
    coreColumn e a w i =
    (∑ j ∈ univ.erase i, e j) + (if i = w then (n : ℂ) • e i else 0) +
        (∑ j, a j) - ((n : ℂ)-1) • e i := by
  rw [coreColumn, ← sum_erase_add univ e (mem_univ i)]
  module

private theorem d_ne (hn : 0 < n) : (↑(Real.sqrt ↑n) : ℂ) ≠ 0 :=
  ofReal_ne_zero.mpr (by positivity)

private theorem b_ne (hn : 2 ≤ n) : (↑(Real.sqrt (↑n - 1)) : ℂ) ≠ 0 := by
  have : (2 : ℝ) ≤ n := by exact_mod_cast hn
  exact ofReal_ne_zero.mpr (Real.sqrt_pos.2 (by linarith)).ne'

private theorem d_mul_d (n : ℕ) :
    (↑(Real.sqrt ↑n) : ℂ) * (↑(Real.sqrt ↑n) : ℂ) = n := by
  rw [← ofReal_mul,Real.mul_self_sqrt (Nat.cast_nonneg n),ofReal_natCast]

private theorem b_mul_b (hn : 2 ≤ n) :
    (↑(Real.sqrt (↑n - 1)) : ℂ) * (↑(Real.sqrt (↑n - 1)) : ℂ) = n - 1 := by
  have : (2 : ℝ) ≤ n := by exact_mod_cast hn
  rw [← ofReal_mul,Real.mul_self_sqrt (by linarith : 0 ≤ (n : ℝ) - 1)]
  push_cast
  rfl

private theorem c_mul (n : ℕ) :
    (↑(Real.sqrt (3 * ↑n)) : ℂ) = (↑(Real.sqrt 3) : ℂ) * ↑(Real.sqrt ↑n) := by
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3),ofReal_mul]

theorem sum_eq (hn : 0 < n) (e : Fin n → E) :
    (∑ i, e i) = (↑(Real.sqrt ↑n) : ℂ) • uniform e :=
  (smul_inv_smul₀ (d_ne hn) _).symm

theorem sum_three (a : Fin 3 → E) :
    (∑ i, a i) = (↑(Real.sqrt 3) : ℂ) • uniform a := by
  simpa using sum_eq (n := 3) (by decide) a

theorem norm_uniform (hn : 0 < n) (he : Orthonormal ℂ e) : ‖uniform e‖ = 1 := by
  have sum_inner_eq : inner ℂ (∑ i, e i) (∑ i, e i) = n := by
    simp only [sum_inner, inner_sum, orthonormal_iff_ite.mp he]
    simp
  have hnorm : ‖∑ i, e i‖ = Real.sqrt ↑n := by
    rw [norm_eq_sqrt_re_inner (𝕜 := ℂ),sum_inner_eq]
    simp
  rw [uniform, norm_smul, hnorm, norm_inv, Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), inv_mul_cancel₀ (by positivity)]

theorem launch_action (hn : 0 < n)
    (hcore : ∀ i, K (e i) = coreColumn e a w i) :
    K (uniform e) = (↑(Real.sqrt ↑n) : ℂ) • e w +
      (↑(Real.sqrt (3 * ↑n)) : ℂ) • uniform a := by
  have hsum : K (∑ i, e i) = (n : ℂ) • e w + (n : ℂ) • (∑ j, a j) := by
    simp only [map_sum,hcore,coreColumn,sum_add_distrib,sum_sub_distrib,
      sum_const, card_univ, Fintype.card_fin, ← Finset.smul_sum,
      sum_ite_eq',mem_univ,ite_true, ← Nat.cast_smul_eq_nsmul ℂ, sub_self, zero_add]
  apply smul_right_injective E (d_ne hn)
  change (↑(Real.sqrt ↑n) : ℂ) • K (uniform e) = _
  rw [← map_smul, ← sum_eq hn, hsum, sum_three, c_mul]
  rw [← d_mul_d n]
  module

theorem transverse_action (hn : 2 ≤ n)
    (hcore : ∀ i, K (e i) = coreColumn e a w i) :
    K (transverse e w) = (↑(Real.sqrt (↑n - 1)) : ℂ) • uniform e - transverse e w := by
  have hp : 0 < n := by omega
  have hmark : K (e w) = (↑(Real.sqrt ↑n) : ℂ) • uniform e +
      (↑(Real.sqrt 3) : ℂ) • uniform a := by
    rw [hcore,coreColumn,ite_eq_left rfl,sub_add_cancel,sum_eq hp,sum_three]
  have hdef : (↑(Real.sqrt (↑n - 1)) : ℂ) • transverse e w =
      (↑(Real.sqrt ↑n) : ℂ) • e w - uniform e := smul_inv_smul₀ (b_ne hn) _
  apply smul_right_injective E (b_ne hn)
  change (↑(Real.sqrt (↑n - 1)) : ℂ) • K (transverse e w) = _
  rw [← map_smul,hdef,map_sub,map_smul,hmark,launch_action hp hcore,c_mul]
  conv_rhs => dsimp only; rw [smul_sub,smul_smul,b_mul_b hn,hdef]
  rw [← d_mul_d n]
  module

theorem entrance_action (hn : 0 < n)
    (hhead : ∀ j, K (a j) = (∑ i, e i) - a j) :
    K (uniform a) = (↑(Real.sqrt (3 * ↑n)) : ℂ) • uniform e - uniform a := by
  have hsum : K (∑ j, a j) = (3 : ℂ) • (∑ i, e i) - ∑ j, a j := by
    simp only [map_sum,hhead,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin]
    rw [← Nat.cast_smul_eq_nsmul ℂ]
    norm_num
  have h3 : (↑(Real.sqrt 3) : ℂ) * ↑(Real.sqrt 3) = 3 := by
    simpa using d_mul_d 3
  apply smul_right_injective E (ofReal_ne_zero.mpr (by positivity) : (↑(Real.sqrt 3) : ℂ) ≠ 0)
  change (↑(Real.sqrt 3) : ℂ) • K (uniform a) = _
  rw [← map_smul, ← sum_three, hsum, sum_three, sum_eq hn, c_mul]
  conv_lhs => rw [← h3]
  module

theorem reduction (hn : 2 ≤ n)
    (hcore : ∀ i, K (e i) = coreColumn e a w i)
    (hhead : ∀ j, K (a j) = (∑ i, e i) - a j) :
    K (uniform e) = uniform e +
      (↑(Real.sqrt (↑n - 1)) : ℂ) • transverse e w +
      (↑(Real.sqrt (3 * ↑n)) : ℂ) • uniform a ∧
    K (transverse e w) = (↑(Real.sqrt (↑n - 1)) : ℂ) • uniform e - transverse e w ∧
    K (uniform a) = (↑(Real.sqrt (3 * ↑n)) : ℂ) • uniform e - uniform a := by
  have hp : 0 < n := by omega
  refine ⟨?_, transverse_action hn hcore, entrance_action hp hhead⟩
  rw [launch_action hp hcore,transverse,smul_inv_smul₀ (b_ne hn)]
  abel

theorem uniform_zero (fe : ∀ i, F (e i) = 0) : F (uniform e) = 0 := by
  simp [uniform, map_sum, fe]

theorem uniform_fixed (fe : ∀ i, F (e i) = e i) : F (uniform e) = uniform e := by
  simp [uniform, map_sum, fe]

theorem transverse_zero (fe : ∀ i, F (e i) = 0) (w : Fin n) :
    F (transverse e w) = 0 := by
  rw [transverse, map_smul, map_sub, map_smul, fe, uniform_zero fe]
  simp

theorem retained (hn : 2 ≤ n)
    (hcore : ∀ i, K (e i) = coreColumn e a w i)
    {C : E →L[ℂ] E} (ce : ∀ i, C (e i) = e i) (ca : ∀ j, C (a j) = a j) (t : ℝ) :
    C (Cut.path n K (uniform e) t) = Cut.path n K (uniform e) t := by
  rw [Cut.path, map_sub, map_smul, map_smul, uniform_fixed ce,
    launch_action (by omega : 0 < n) hcore, map_add, map_smul, map_smul, ce, uniform_fixed ca]

theorem head_norm (hn : 2 ≤ n)
    (hcore : ∀ i, K (e i) = coreColumn e a w i)
    (hhead : ∀ j, K (a j) = (∑ i, e i) - a j)
    (fe : ∀ i, F (e i) = 0) (fa : ∀ j, F (a j) = a j) (oa : Orthonormal ℂ a)
    {t : ℝ} (ht : t ∈ Set.Icc 0 (Real.pi / (4 * Real.sqrt ↑n))) :
    ‖F (Cut.path n K (uniform e) t)‖ = Real.sqrt 3 / 2 * Real.sin (2 * Real.sqrt ↑n * t) :=
  Cut.head_norm hn (reduction hn hcore hhead).1 (uniform_zero fe)
    (transverse_zero fe w) (uniform_fixed fa) (norm_uniform (by decide) oa) ht

theorem cut_deriv (hn : 2 ≤ n)
    (hcore : ∀ i, K (e i) = coreColumn e a w i)
    (hhead : ∀ j, K (a j) = (∑ i, e i) - a j) (t : ℝ) :
    HasDerivAt (Cut.path n K (uniform e)) ((-I) • K (Cut.path n K (uniform e) t)) t := by
  obtain ⟨hx,hy,hh⟩ := reduction hn hcore hhead
  exact Cut.deriv_path hn hx hy hh t

end Thread.Clique

