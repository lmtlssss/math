import HalfCrossing
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Abel

/-!
The first comparison is on the entire Hilbert space. The second comparison
is on the core and first sites. Each uses an actual exponential in the
backwards interaction frame. The real inner product is the real part of
the complex inner product when the ambient space is complex.
-/
noncomputable section
open NormedSpace Set
namespace Thread.Interaction
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

def frame (A : E →L[ℝ] E) (t : ℝ) : E →L[ℝ] E := exp (t • (-A))

def Conservative (A : E →L[ℝ] E) : Prop := ∀ z, inner ℝ z (A z) = 0

theorem frame_norm {A : E →L[ℝ] E} (hA : Conservative A) (t : ℝ) (z : E) :
    ‖frame A t z‖ = ‖z‖ := by
  let f : ℝ → E := fun x => frame A x z
  have df (x : ℝ) : HasDerivAt f (-(A (f x))) x := by
    have h := (hasDerivAt_exp_smul_const' (-A) x).clm_apply (hasDerivAt_const x z)
    simpa [f, frame, mul_apply_eq_comp] using h
  have dh (x : ℝ) : HasDerivAt (fun u => ‖f u‖ ^ 2) 0 x := by
    simpa [inner_neg_right, hA (f x)] using (df x).norm_sq
  have he := is_const_of_deriv_eq_zero (fun x => (dh x).differentiableAt)
    (fun x => (dh x).deriv) t 0
  have e : ‖frame A t z‖ ^ 2 = ‖z‖ ^ 2 := by simpa [f, frame] using he
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp e

theorem frame_deriv (A : E →L[ℝ] E) {f : ℝ → E} {v : E} {t : ℝ}
    (h : HasDerivAt f v t) :
    HasDerivAt (fun x => frame A x (f x)) (frame A t (v - A (f t))) t := by
  have d := (hasDerivAt_exp_smul_const (-A) t).clm_apply h
  simpa [frame, mul_apply_eq_comp, sub_eq_add_neg, add_comm] using d

/-- A unit-strength junction between the first sites and all later sites.
C retains the core and first sites. F keeps only the first sites. A, B
are the skew generators for the attached and detached evolutions. -/
structure Junction (A B C F : E →L[ℝ] E) : Prop where
  full : Conservative A
  cut : Conservative B
  outgoing : ∀ z, ‖A (C z) - B (C z)‖ ≤ ‖F z‖
  incoming : ∀ z, ‖C (A z) - B (C z)‖ ≤ ‖z‖
  closed : ∀ z, C (A (C z)) = B (C z)
  head : ∀ z, F (C z) = F z
  contraction : ∀ z, ‖F z‖ ≤ ‖z‖

theorem compare {A B C F : E →L[ℝ] E} (J : Junction A B C F)
    {n : ℕ} (hn : 2 ≤ n) {u g : ℝ → E}
    (hu : ∀ t, HasDerivAt u (A (u t)) t)
    (hg : ∀ t, HasDerivAt g (B (g t)) t)
    (h0 : u 0 = g 0) (hc : ∀ t, C (g t) = g t)
    (ha : ∀ t ∈ Icc 0 (crossEnd n), ‖F (g t)‖ = cutAmp n t) :
    ∀ t ∈ Icc 0 (crossEnd n), |‖F (u t)‖ - cutAmp n t| ≤ returnBound n t := by
  let d := fun t => frame A t (u t - g t)
  let e := fun t => frame B t (C (u t) - g t)
  have hd (t : ℝ) : HasDerivAt d (frame A t (A (g t) - B (g t))) t := by
    have h := frame_deriv A ((hu t).sub (hg t))
    change HasDerivAt d (frame A t (A (u t) - B (g t) - A (u t - g t))) t at h
    rw [map_sub A, show A (u t) - B (g t) - (A (u t) - A (g t)) = A (g t) - B (g t) by abel] at h
    exact h
  have he (t : ℝ) : HasDerivAt e (frame B t (C (A (u t)) - B (C (u t)))) t := by
    have h := frame_deriv B ((C.hasFDerivAt.comp_hasDerivAt t (hu t)).sub (hg t))
    change HasDerivAt e (frame B t (C (A (u t)) - B (g t) - B (C (u t) - g t))) t at h
    rw [map_sub B, show C (A (u t)) - B (g t) - (B (C (u t)) - B (g t)) =
      C (A (u t)) - B (C (u t)) by abel] at h
    exact h
  have hd0 : d 0 = 0 := by simp [d, h0]
  have he0 : e 0 = 0 := by simp [e, h0, hc]
  have f1 : ∀ t ∈ Icc 0 (crossEnd n), ‖frame A t (A (g t) - B (g t))‖ ≤ cutAmp n t := by
    intro t ht
    rw [frame_norm J.full, ← ha t ht]
    simpa only [hc] using J.outgoing (g t)
  have f2 : ∀ t ∈ Icc 0 (crossEnd n), ‖frame B t (C (A (u t)) - B (C (u t)))‖ ≤ ‖d t‖ := by
    intro t _
    unfold d
    rw [frame_norm J.full, frame_norm J.cut]
    have hz := J.closed (g t)
    rw [hc] at hz
    have h := J.incoming (u t - g t)
    rw [map_sub A, map_sub C, map_sub C, map_sub B, hz, hc, sub_sub_sub_cancel_right] at h
    exact h
  intro t ht
  have eb := two_pass_bound hn hd he hd0 he0 f1 f2 t ht
  unfold e at eb
  rw [frame_norm J.cut] at eb
  rw [← ha t ht]
  apply (abs_norm_sub_norm_le _ _).trans
  have h := J.contraction (C (u t) - g t)
  rw [map_sub F, J.head] at h
  exact h.trans eb

end Thread.Interaction
