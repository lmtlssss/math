import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! From a relative Gram witness to a common isometry. -/
noncomputable section
namespace Abilitesophi.Conversion
open scoped InnerProductSpace
open Finset
variable {ι H V : Type} [Fintype ι]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]

def synthesis (s : ι → H) : (ι → ℂ) →ₗ[ℂ] H where
  toFun c := ∑ i, c i • s i
  map_add' a b := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' a b := by simp [mul_smul, Finset.smul_sum]

theorem realize (s t : ι → H) (hg : ∀ i j, ⟪s i,s j⟫_ℂ = ⟪t i,t j⟫_ℂ) :
    ∃ U : H ≃ₗᵢ[ℂ] H, ∀ i, U (s i) = t i := by
  classical
  let A := synthesis s
  let B := synthesis t
  have same (v : ι → ℂ) : ‖B v‖ = ‖A v‖ := by
    have h : ⟪A v,A v⟫_ℂ = ⟪B v,B v⟫_ℂ := by
      change ⟪∑ i, v i • s i, ∑ j, v j • s j⟫_ℂ =
        ⟪∑ i, v i • t i, ∑ j, v j • t j⟫_ℂ
      simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right, hg]
    have hs : ‖A v‖ ^ 2 = ‖B v‖ ^ 2 := by
      rw [@InnerProductSpace.norm_sq_eq_re_inner ℂ, @InnerProductSpace.norm_sq_eq_re_inner ℂ, h]
    nlinarith [norm_nonneg (A v), norm_nonneg (B v)]
  obtain ⟨R, hR⟩ := A.rangeRestrict.exists_rightInverse_of_surjective A.range_rangeRestrict
  have ret (v : A.range) : A (R v) = v := by
    exact congrArg Subtype.val (LinearMap.congr_fun hR v)
  let L : A.range →ₗᵢ[ℂ] H :=
    { toLinearMap := B.comp R
      norm_map' := fun v => by
        change ‖B (R v)‖ = ‖(v:H)‖
        rw [same, ret] }
  have mapA (v : ι → ℂ) : L.extend (A v) = B v := by
    let w := A.rangeRestrict v
    change L.extend (w:H) = _
    rw [LinearIsometry.extend_apply]
    change B (R w) = B v
    apply sub_eq_zero.mp
    rw [← map_sub, ← norm_eq_zero, same, map_sub, ret]
    change ‖A v - A v‖ = 0
    simp
  refine ⟨L.extend.toLinearIsometryEquiv rfl, fun i => ?_⟩
  change L.extend (s i) = t i
  have h := mapA (fun j => if j = i then 1 else 0)
  simpa [A, B, synthesis, ite_smul] using h

abbrev Pair (V : Type) := WithLp 2 (V × V)
abbrev Joint (H V : Type) := WithLp 2 (H × Pair V)
def pair {E F : Type} (x : E) (y : F) := WithLp.toLp 2 (x,y)
def before (O : V ≃ₗᵢ[ℂ] V) (u v : V) : Pair V :=
  pair ((1/2 : ℂ) • (O.symm u + v)) ((1/2 : ℂ) • (u - O v))
def after (O : V ≃ₗᵢ[ℂ] V) (u v : V) : Pair V :=
  pair ((1/2 : ℂ) • (u + O v)) ((1/2 : ℂ) • (O.symm u - v))

omit [FiniteDimensional ℂ V] in
theorem query (O : V ≃ₗᵢ[ℂ] V) (u v : V) :
    pair (O (before O u v).ofLp.1) (O.symm (before O u v).ofLp.2) = after O u v := by
  simp [pair, before, after]

theorem transduce (s t : ι → H) (O : ι → V ≃ₗᵢ[ℂ] V) (u v : ι → V)
    (h : ∀ i j, ⟪s i,s j⟫_ℂ - ⟪t i,t j⟫_ℂ =
      ⟪u i,O i (v j) - O j (v j)⟫_ℂ) :
    ∃ U : Joint H V ≃ₗᵢ[ℂ] Joint H V, ∀ i,
      U (pair (s i) (after (O i) (u i) (v i))) =
        pair (t i) (before (O i) (u i) (v i)) := by
  apply realize (fun i => pair (s i) (after (O i) (u i) (v i)))
    (fun i => pair (t i) (before (O i) (u i) (v i)))
  intro i j
  have h1 := h i j
  have h2 := congrArg (starRingEnd ℂ) (h j i)
  simp only [map_sub, inner_conj_symm] at h2
  have shift := (O i).symm.inner_map_eq_flip (u i) (v j)
  rw [LinearIsometryEquiv.symm_symm] at shift
  rw [inner_sub_right, ← shift] at h1
  rw [inner_sub_left, (O j).inner_map_eq_flip] at h2
  simp only [before, after, pair, WithLp.prod_inner_apply,
    inner_smul_left, inner_smul_right, inner_add_left, inner_add_right, inner_sub_left,
    inner_sub_right, map_div₀, map_one, map_ofNat]
  linear_combination (h1 + h2)/2

end Abilitesophi.Conversion
