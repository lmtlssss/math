import Agreement
import Exposure

/-! A self-adjoint Hamiltonian and two columns suffice to control the
search error. The coupling vectors can have arbitrary directions. -/
noncomputable section
namespace Thread.Exposure
open Complex Tails Interaction
attribute [local instance] InnerProductSpace.complexToReal
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {n : ℕ} {H : E →L[ℂ] E} {s w vs vw : E}

def quadrature (n : ℕ) (s w : E) (t : ℝ) : E :=
  (↑(Real.cos (Real.sqrt ↑n * t)) : ℂ) • s -
    (I * ↑(Real.sin (Real.sqrt ↑n * t)) : ℂ) • w

omit [CompleteSpace E] in
theorem free_deriv (hs : H s = (↑(Real.sqrt ↑n) : ℂ) • w + vs)
    (hw : H w = (↑(Real.sqrt ↑n) : ℂ) • s + vw) (t : ℝ) :
    HasDerivAt (quadrature n s w)
      ((-I) • (H (quadrature n s w t) - quadrature n vs vw t)) t := by
  let k := Real.sqrt ↑n
  have ht : HasDerivAt (fun v : ℝ => k * v) k t := by
    simpa only [mul_one] using (hasDerivAt_id' t).const_mul k
  have hc := ((Real.hasDerivAt_cos (k * t)).comp t ht).ofReal_comp
  have hv := ((Real.hasDerivAt_sin (k * t)).comp t ht).ofReal_comp
  have hd := (hc.smul_const s).sub ((hv.const_mul I).smul_const w)
  change HasDerivAt (quadrature n s w) _ t at hd
  convert hd using 1
  have hclean : H (quadrature n s w t) - quadrature n vs vw t =
      (↑(Real.cos (k * t)) : ℂ) • ((k : ℂ) • w) -
      (I * ↑(Real.sin (k * t)) : ℂ) • ((k : ℂ) • s) := by
    unfold quadrature
    rw [map_sub,map_smul,map_smul,hs,hw,smul_add,smul_add]
    unfold k
    abel
  rw [hclean]
  simp only [ofReal_mul,ofReal_neg,smul_sub,smul_smul]
  rw [show (-I) * (I * ↑(Real.sin (k * t)) * (k : ℂ)) =
      ↑(Real.sin (k * t)) * (k : ℂ) by
        linear_combination -(↑(Real.sin (k * t)) * (k : ℂ)) * Complex.I_sq]
  module

theorem source_distance (hn : 0 < n) (hH : IsSelfAdjoint H)
    (hs : H s = (↑(Real.sqrt ↑n) : ℂ) • w + vs)
    (hw : H w = (↑(Real.sqrt ↑n) : ℂ) • s + vw) :
    ‖evolution H hH (searchTime n) s - (-I) • w‖ ≤
      (‖vs‖ + ‖vw‖) / Real.sqrt ↑n := by
  let A := generator H
  let u := fun t => evolution H hH t s
  let g := quadrature n s w
  let d := fun t => frame A t (u t - g t)
  have hA : Conservative A := by
    intro z
    have hz := (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hH).im_inner_self_apply z
    change (inner ℂ z (H z)).im = 0 at hz
    rw [real_inner_eq_re_inner ℂ]
    change (inner ℂ z ((-I) • H z)).re = 0
    simp [inner_smul_right, Complex.mul_re, hz]
  have hd (t : ℝ) : HasDerivAt d (frame A t ((-I) • quadrature n vs vw t)) t := by
    have h := frame_deriv A ((evolution_deriv H hH s t).sub (free_deriv hs hw t))
    change HasDerivAt d (frame A t
      ((-I) • H (u t) - (-I) • (H (g t) - quadrature n vs vw t) -
        (-I) • H (u t - g t))) t at h
    rw [map_sub H, smul_sub,smul_sub,
      show (-I) • H (u t) - ((-I) • H (g t) - (-I) • quadrature n vs vw t) -
        ((-I) • H (u t) - (-I) • H (g t)) = (-I) • quadrature n vs vw t by abel] at h
    exact h
  have h0 : d 0 = 0 := by simp [d,u,g,evolution_zero,quadrature]
  have h := state_error hn (a := ‖vs‖) (b := ‖vw‖) hd h0 (fun t ht => by
    rw [frame_norm hA,norm_smul,norm_neg,norm_I,one_mul]
    exact source_bound hn vs vw ht)
  unfold d at h
  rw [frame_norm hA, show g (searchTime n) = (-I) • w by
    simp [g,quadrature,search_angle hn]] at h
  exact h

theorem source_law (hn : 0 < n) (hH : IsSelfAdjoint H)
    (hs : H s = (↑(Real.sqrt ↑n) : ℂ) • w + vs)
    (hw : H w = (↑(Real.sqrt ↑n) : ℂ) • s + vw)
    (ns : ‖s‖ = 1) (nw : ‖w‖ = 1) :
    1 - ‖inner ℂ w (evolution H hH (searchTime n) s)‖ ^ 2 ≤
      (‖vs‖ + ‖vw‖)^2 / n := by
  have hu : ‖evolution H hH (searchTime n) s‖ = 1 := by rw [LinearIsometryEquiv.norm_map,ns]
  have h := (target_loss nw hu (-I)).trans
    (pow_le_pow_left₀ (norm_nonneg _) (source_distance hn hH hs hw) 2)
  rwa [div_pow,Real.sq_sqrt (by positivity : 0 ≤ (n : ℝ))] at h

/-- With arbitrary residuals, there is no restriction on either column. -/
theorem residual_law (hn : 0 < n) (hH : IsSelfAdjoint H) (ns : ‖s‖ = 1) (nw : ‖w‖ = 1) :
    1 - ‖inner ℂ w (evolution H hH (searchTime n) s)‖ ^ 2 ≤
      (‖H s - (↑(Real.sqrt ↑n) : ℂ) • w‖ + ‖H w - (↑(Real.sqrt ↑n) : ℂ) • s‖)^2 / n :=
  source_law hn hH (by abel) (by abel) ns nw

section Columns
open Clique Finset
variable {e v : Fin n → E} {m : Fin n}

/-- Arbitrary coupling vectors, one per core vertex, in the rotating frame. -/
theorem column_law (hn : 0 < n) (hH : IsSelfAdjoint H) (he : Orthonormal ℂ e)
    (h : ∀ i, H (e i) = coreColumn e (fun _ => 0) m i + v i) :
    1 - ‖inner ℂ (e m) (evolution H hH (searchTime n) (uniform e))‖ ^ 2 ≤
      (‖uniform v‖ + ‖v m‖)^2 / n := by
  have hsum : H (∑ i, e i) = (n : ℂ) • e m + ∑ i, v i := by
    simp only [map_sum,h,coreColumn,sum_const_zero,add_zero,sum_add_distrib,sum_sub_distrib,
      sum_const,card_univ,Fintype.card_fin,← Finset.smul_sum,sum_ite_eq',mem_univ,ite_true,
      ← Nat.cast_smul_eq_nsmul ℂ,sub_self,zero_add]
  have hs : H (uniform e) = (↑(Real.sqrt ↑n) : ℂ) • e m + uniform v := by
    apply smul_right_injective E (ofReal_ne_zero.mpr (by positivity : Real.sqrt ↑n ≠ 0))
    change (↑(Real.sqrt ↑n) : ℂ) • H (uniform e) = _
    rw [← map_smul,← sum_eq hn,hsum]
    conv_rhs => dsimp only
    rw [smul_add,← sum_eq hn,smul_smul,
      ← ofReal_mul,Real.mul_self_sqrt (Nat.cast_nonneg n),ofReal_natCast]
  have hw : H (e m) = (↑(Real.sqrt ↑n) : ℂ) • uniform e + v m := by
    rw [h,coreColumn,ite_eq_left rfl,sub_add_cancel,sum_const_zero,add_zero,sum_eq hn]
  exact source_law hn hH hs hw (norm_uniform hn he) (he.1 m)

/-- One unit entrance at every vertex, with mutually orthogonal entrances. -/
theorem one_per_vertex (hn : 0 < n) (hH : IsSelfAdjoint H) (he : Orthonormal ℂ e)
    (hv : Orthonormal ℂ v) (h : ∀ i, H (e i) = coreColumn e (fun _ => 0) m i + v i) :
    1 - ‖inner ℂ (e m) (evolution H hH (searchTime n) (uniform e))‖ ^ 2 ≤ 4 / n := by
  have hb := column_law hn hH he h
  rw [norm_uniform hn hv, hv.1] at hb
  rw [show ((1:ℝ) + 1)^2 = 4 by norm_num] at hb
  exact hb

end Columns
end Thread.Exposure
