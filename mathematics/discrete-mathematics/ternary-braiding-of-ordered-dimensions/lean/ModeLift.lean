import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Lifting a plane eigenvector through the exterior

The two residual components are specified separately. Their norm sum
controls the error in the Hilbert direct sum, independently of dimension.
The resolvent equation has a solution when the exterior norm is smaller
than the modulus of the plane eigenvalue.
-/
noncomputable section
open Submodule
open scoped InnerProductSpace
namespace Thread.ModeLift

variable {E K : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (A : E →L[ℂ] E) (V : E →L[ℂ] K) (D : K →L[ℂ] K)
    (P : Submodule ℂ E) [P.HasOrthogonalProjection]

/-- H applied to its two components. -/
def block (x : E) (y : K) : E × K :=
  (A x + V.adjoint y, V x + D y)

/-- Component of the lift in the complement of the search plane. -/
def correction (l : ℂ) (y : K) : E :=
  (l + 1)⁻¹ • Pᗮ.starProjection (V.adjoint y)

/-- The inverse outside the norm disk, applied to the source. -/
theorem exterior_exists {l : ℂ} (hD : ‖D‖ < ‖l‖) (u : K) :
    ∃ y : K, l • y - D y = u := by
  have hp := (norm_nonneg D).trans_lt hD
  have hs : ‖l⁻¹ • D‖ < 1 := by
    rw [norm_smul, norm_inv, inv_mul_lt_iff₀ hp, mul_one]
    exact hD
  obtain ⟨B,hB⟩ := isUnit_one_sub_of_norm_lt_one hs
  let y := (↑B⁻¹ : K →L[ℂ] K) (l⁻¹ • u)
  have hy : (1 - l⁻¹ • D) y = l⁻¹ • u := by
    rw [← hB]
    unfold y
    rw [← mul_apply_eq_comp, Units.mul_inv, one_apply_eq_self]
  rw [sub_apply, one_apply_eq_self,
    smul_apply] at hy
  have hh := congrArg (fun z : K => l • z) hy
  rw [smul_sub, smul_inv_smul₀ (norm_pos_iff.mp hp),
    smul_inv_smul₀ (norm_pos_iff.mp hp)] at hh
  exact ⟨y,hh⟩

variable {n : ℕ} {l : ℂ} {v : E} {y : K}

theorem lift_identity
    (hA : ∀ x ∈ P, A x ∈ P) (hQ : ∀ x ∈ Pᗮ, A x = -x)
    (hv : v ∈ P) (hl : l + 1 ≠ 0)
    (heig : P.starProjection (A v + (n : ℂ)⁻¹ • V.adjoint (V v)) = l • v)
    (hy : l • y - D y = V v) :
    let z := correction V P l y
    block A V D (v + z) y - (l • (v + z), l • y) =
      (P.starProjection (V.adjoint (y - (n : ℂ)⁻¹ • V v)), V z) := by
  let z := correction V P l y
  have hz : z ∈ Pᗮ := Pᗮ.smul_mem _ (Pᗮ.starProjection_apply_mem _)
  have hz' : V.adjoint y = P.starProjection (V.adjoint y) + (l + 1) • z := by
    unfold z correction
    rw [smul_inv_smul₀ hl, starProjection_add_starProjection_orthogonal]
  rw [map_add, starProjection_eq_self_iff.mpr (hA v hv), map_smul] at heig
  apply Prod.ext
  · change A (v + z) + V.adjoint y - l • (v + z) =
      P.starProjection (V.adjoint (y - (n : ℂ)⁻¹ • V v))
    rw [map_add, hQ z hz, hz', smul_add, ← heig, map_sub, map_smul, map_sub, map_smul]
    module
  · change V (v + z) + D y - l • y = V z
    rw [map_add, ← hy]
    module

omit [CompleteSpace E] [CompleteSpace K] in
theorem exterior_bound (hD : ‖D‖ < ‖l‖)
    (hy : l • y - D y = V v) :
    ‖y‖ ≤ ‖V‖ * ‖v‖ / (‖l‖ - ‖D‖) := by
  have h := norm_sub_norm_le (l • y) (D y)
  rw [norm_smul, hy] at h
  rw [le_div_iff₀ (sub_pos.mpr hD)]
  nlinarith only [h,D.le_opNorm y,V.le_opNorm v]

omit [CompleteSpace E] [CompleteSpace K] in
/-- The error in replacing the true exterior response by Vv/n. -/
theorem response_bound (hn : 0 < n)
    (hy : l • y - D y = V v) :
    ‖y - (n : ℂ)⁻¹ • V v‖ ≤ (‖(n : ℂ) - l‖ + ‖D‖) * ‖y‖ / n := by
  have hk : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have h : (n : ℂ) • (y - (n : ℂ)⁻¹ • V v) = ((n : ℂ) - l) • y + D y := by
    rw [smul_sub, smul_inv_smul₀ hk, ← hy]
    module
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < n), mul_comm, ← Complex.norm_natCast,
    ← norm_smul, h, add_mul]
  exact (norm_add_le _ _).trans (add_le_add (norm_smul _ _).le (D.le_opNorm y))

theorem correction_bound (l : ℂ) (y : K) :
    ‖correction V P l y‖ ≤ ‖V‖ * ‖y‖ / ‖l + 1‖ := by
  rw [correction, norm_smul, norm_inv, inv_mul_eq_div]
  apply div_le_div_of_nonneg_right _ (norm_nonneg _)
  refine (Pᗮ.norm_starProjection_apply_le _).trans ?_
  simpa only [ContinuousLinearMap.adjoint.norm_map] using V.adjoint.le_opNorm y

/-- A simultaneous quantitative estimate for both residual components. -/
theorem residual_bound (hn : 0 < n)
    (hA : ∀ x ∈ P, A x ∈ P) (hQ : ∀ x ∈ Pᗮ, A x = -x)
    (hv : v ∈ P) (hl : l + 1 ≠ 0)
    (heig : P.starProjection (A v + (n : ℂ)⁻¹ • V.adjoint (V v)) = l • v)
    (hy : l • y - D y = V v) :
    let z := correction V P l y
    let r := block A V D (v + z) y - (l • (v + z), l • y)
    ‖r.1‖ + ‖r.2‖ ≤ ‖V‖ * (((‖(n : ℂ) - l‖ + ‖D‖) * ‖y‖ / n) +
      ‖V‖ * ‖y‖ / ‖l + 1‖) := by
  have h := lift_identity A V D P hA hQ hv hl heig hy
  dsimp only at h ⊢
  rw [h, mul_add]
  apply add_le_add
  · refine (P.norm_starProjection_apply_le _).trans ((V.adjoint.le_opNorm _).trans ?_)
    rw [ContinuousLinearMap.adjoint.norm_map]
    exact mul_le_mul_of_nonneg_left (response_bound V D hn hy) (norm_nonneg _)
  · exact (V.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (correction_bound V P l y) (norm_nonneg _))

end Thread.ModeLift
