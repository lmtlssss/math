import RaysColumns
import Agreement
import Launch

/-! Quantitative stability of the explicit clock. Keep the difference of
the entrance vectors until the last step. Phase information is retained. -/
noncomputable section
open Real Set
namespace Thread.Interaction
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

theorem vector_compare {A B C F : E →L[ℝ] E} (J : Junction A B C F)
    {n : ℕ} (hn : 2 ≤ n) {u g : ℝ → E}
    (hu : ∀ t, HasDerivAt u (A (u t)) t)
    (hg : ∀ t, HasDerivAt g (B (g t)) t)
    (h0 : u 0 = g 0) (hc : ∀ t, C (g t) = g t)
    (ha : ∀ t ∈ Icc 0 (crossEnd n), ‖F (g t)‖ = cutAmp n t) :
    ∀ t ∈ Icc 0 (crossEnd n), ‖u t - g t‖ ≤ leakBound n t ∧ ‖F (u t) - F (g t)‖ ≤ returnBound n t := by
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
  have db := derivative_fence hd (leakBound_deriv hn) hd0 (by simp [leakBound]) f1 t ht
  unfold d at db
  rw [frame_norm J.full] at db
  refine ⟨db,?_⟩
  have h := J.contraction (C (u t) - g t)
  rw [map_sub F, J.head] at h
  exact h.trans eb

end Thread.Interaction

namespace Thread.Rays
variable {n : ℕ}
attribute [local instance] InnerProductSpace.complexToReal

theorem strict_majorant (hn : 2 ≤ n) :
    StrictMonoOn (returnBound n) (Icc 0 (crossEnd n)) := by
  have hn' : 0 < n := by omega
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (fun x _ => (returnBound_deriv hn x).continuousAt.continuousWithinAt)
  intro x hx
  rw [interior_Icc] at hx
  have hpos : 0 < 2 * √(n:ℝ) * x := mul_pos (by positivity) hx.1
  have hhi : 2 * √(n:ℝ) * x < π / 2 := by
    rw [← cutAngle_end hn]
    exact mul_lt_mul_of_pos_left hx.2 (by positivity)
  have hc := Real.strictAntiOn_cos (show (0:ℝ) ∈ Icc 0 π from ⟨le_rfl,Real.pi_pos.le⟩)
    ⟨hpos.le, by linarith [Real.pi_pos]⟩ hpos
  rw [Real.cos_zero] at hc
  rw [(returnBound_deriv hn x).deriv,leakBound]
  exact mul_pos (by positivity) (sub_pos.mpr hc)

theorem nominal_strict (hn : 2 ≤ n) : returnBound n (nominalTime n) < clockError n := by
  have hn' : 0 < n := by omega
  rw [← returnBound_end hn]
  apply strict_majorant hn (nominalTime_mem hn) ⟨(crossEnd_pos hn).le,le_rfl⟩
  rw [nominalTime,div_lt_iff₀ (by positivity : 0 < 2 * √(n : ℝ)),
    mul_comm (crossEnd n),cutAngle_end hn,arcsin_lt_pi_div_two]
  rw [Real.sqrt_lt (by positivity) (by norm_num)]
  norm_num

def fullPath (w : Fin n) (t : ℝ) :=
  Tails.evolution (H w) (selfAdjoint_H w) t (Clique.uniform (e false))

def cutPath (w : Fin n) := Cut.path n (K w) (Clique.uniform (e false))

theorem perturbation (hn : 2 ≤ n) (w : Fin n) (t : ℝ) (ht : t ∈ Icc 0 (crossEnd n)) :
    ‖fullPath w t - cutPath w t‖ ≤ leakBound n t ∧
    ‖(F n).starProjection (fullPath w t) - (F n).starProjection (cutPath w t)‖ ≤
      returnBound n t := by
  have hk (i : Fin n) : K w (e false i) = Clique.coreColumn (e false) (a n) w i := by
    simp [K_e,Clique.coreColumn]
  exact Interaction.vector_compare (junction w) hn (u := fullPath w) (g := cutPath w)
    (Tails.evolution_deriv _ (selfAdjoint_H w) _) (Clique.cut_deriv hn hk (K_a w))
    (by rw [fullPath,cutPath,Tails.evolution_zero,Cut.path_zero])
    (Clique.retained hn hk (C_e false) (C_a n))
    (fun _ ht => Clique.head_norm hn hk (K_a w) (F_e false) (F_a n) (orthonormal_a n) ht)
    t ht

def errorAt (w : Fin n) (t : ℝ) :=
  ‖(F n).starProjection (fullPath w t)‖ ^ 2 - 1 / 2

def wrongAt (w : Fin n) (t : ℝ) :=
  ‖(Launch.plane e).starProjection
    (Echo.echo (Tails.evolution (H w) (selfAdjoint_H w) t) (F n)
      (Clique.uniform (e false)))‖ ^ 2

theorem exact_error (hn : 2 ≤ n) (w : Fin n) (t : ℝ) :
    wrongAt w t = 4 * errorAt w t ^ 2 := by
  have hF : F n ≤ Launch.sector e := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact Launch.orth e (fun i => inner_e_a true i j)
  have ho (i j : Fin n) : inner ℂ (e true i) (e false j) = 0 := by simp [inner_e_e]
  have hd (i : Fin n) : H w (e true i) = Clique.coreColumn (e true) (fun _ => 0) w i := by
    simp [H_e,Clique.coreColumn]
  exact Echo.wrong_probability _ _ _ (Launch.sector e) hF
    (Tails.evolution_dark_complement _ (selfAdjoint_H w) _ w hd t) (Launch.preserved e ho)
    _ (Launch.inter e ho) (Launch.inside e false)
    (Clique.norm_uniform (by omega : 0 < n) (orthonormal_e n false)) _
    (by rw [errorAt,fullPath,add_sub_cancel])

/-- Strict inequalities hold because the nominal setting is interior. -/
theorem nominal (hn : 2 ≤ n) (w : Fin n) :
    ‖(F n).starProjection (fullPath w (nominalTime n)) -
      (F n).starProjection (cutPath w (nominalTime n))‖ < clockError n ∧
    |errorAt w (nominalTime n)| < 2 * clockError n ∧
    wrongAt w (nominalTime n) < 16 * clockError n ^ 2 := by
  let x := (F n).starProjection (fullPath w (nominalTime n))
  let y := (F n).starProjection (cutPath w (nominalTime n))
  have hk (i : Fin n) : K w (e false i) = Clique.coreColumn (e false) (a n) w i := by
    simp [K_e,Clique.coreColumn]
  have hx : ‖x‖ ≤ 1 := by
    apply ((F n).norm_starProjection_apply_le _).trans
    rw [fullPath,LinearIsometryEquiv.norm_map,
      Clique.norm_uniform (by omega : 0 < n) (orthonormal_e n false)]
  have hy : ‖y‖ ^ 2 = 1 / 2 := by
    have hy' : ‖y‖ = cutAmp n (nominalTime n) :=
      Clique.head_norm hn hk (K_a w) (F_e false) (F_a n) (orthonormal_a n) (nominalTime_mem hn)
    rw [hy', nominalTime_half hn]
  have hs : |‖x‖ + ‖y‖| ≤ 2 := by
    rw [abs_of_nonneg (by positivity)]
    nlinarith [sq_nonneg (‖y‖ - 1)]
  have hv : ‖x - y‖ < clockError n :=
    lt_of_le_of_lt (perturbation hn w _ (nominalTime_mem hn)).2 (nominal_strict hn)
  have he : |errorAt w (nominalTime n)| < 2 * clockError n := by
    change |‖x‖ ^ 2 - 1 / 2| < _
    rw [← hy,sq_sub_sq,abs_mul]
    exact mul_lt_mul_of_le_of_lt_of_nonneg_of_pos hs
      (lt_of_le_of_lt (abs_norm_sub_norm_le _ _) hv) (abs_nonneg _) (by norm_num)
  refine ⟨hv,he,?_⟩
  rw [exact_error hn]
  have hsq := sq_lt_sq' (neg_lt_of_abs_lt he) (lt_of_abs_lt he)
  calc
    _ < 4 * (2 * clockError n)^2 := mul_lt_mul_of_pos_left hsq (by norm_num)
    _ = _ := by ring

end Thread.Rays
