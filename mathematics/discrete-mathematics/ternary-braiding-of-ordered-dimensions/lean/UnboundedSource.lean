import SourceLaw

/-! For an unbounded self-adjoint generator it is enough to know the
derivative of the adjoint flow on two vectors. The source directions
need only belong to the Hilbert space. -/
noncomputable section
namespace Thread.Exposure
open Complex
attribute [local instance] InnerProductSpace.complexToReal
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {n : ℕ} {s w vs vw : E} (U : ℝ → E ≃ₗᵢ[ℂ] E)
  (hs : ∀ t, HasDerivAt (fun t => U t s)
    (I • U t ((↑(Real.sqrt ↑n) : ℂ) • w + vs)) t)
  (hw : ∀ t, HasDerivAt (fun t => U t w)
    (I • U t ((↑(Real.sqrt ↑n) : ℂ) • s + vw)) t)
include hs hw

/-- Differentiate the cosine and sine components separately. -/
theorem two_vector_deriv (t : ℝ) :
    HasDerivAt (fun r => U r (quadrature n s w r))
      (I • U t (quadrature n vs vw t)) t := by
  let k := Real.sqrt ↑n
  have ht : HasDerivAt (fun v : ℝ => k * v) k t := by
    simpa only [mul_one] using (hasDerivAt_id' t).const_mul k
  have hc := ((Real.hasDerivAt_cos (k * t)).comp t ht).ofReal_comp
  have hv := ((Real.hasDerivAt_sin (k * t)).comp t ht).ofReal_comp
  have hd := (hc.smul (hs t)).sub ((hv.const_mul I).smul (hw t))
  have he : (fun r => U r (quadrature n s w r)) =
      (fun r => quadrature n (U r s) (U r w) r) := by
    funext r
    rw [quadrature,map_sub,map_smul,map_smul,quadrature]
  rw [he]
  change HasDerivAt (fun r => quadrature n (U r s) (U r w) r) _ t at hd
  convert hd using 1
  simp only [Function.comp_apply,quadrature,map_sub,map_add,map_smul,ofReal_mul,ofReal_neg,smul_add,smul_sub,
    smul_smul,k]
  have hI (z : ℂ) : I * z * I = -z := by rw [mul_right_comm,I_mul_I,neg_one_mul]
  simp only [← mul_assoc,I_mul_I,hI]
  module

/-- The norm error of the forward evolution at the bare search time. -/
theorem two_vector_distance (hn : 0 < n) (h0 : U 0 s = s) :
    ‖(U (searchTime n)).symm s - (-I) • w‖ ≤
      (‖vs‖ + ‖vw‖) / Real.sqrt ↑n := by
  have hd (t : ℝ) := (two_vector_deriv U hs hw t).sub_const s
  have hb := state_error hn (a := ‖vs‖) (b := ‖vw‖) hd
    (by simp [quadrature,h0]) (fun t ht => by
      rw [norm_smul,norm_I,one_mul,LinearIsometryEquiv.norm_map]
      exact source_bound hn vs vw ht)
  rw [show quadrature n s w (searchTime n) = (-I) • w by
    simp [quadrature,search_angle hn],norm_sub_rev] at hb
  rw [← (U (searchTime n)).norm_map ((U (searchTime n)).symm s - (-I) • w),
    map_sub,LinearIsometryEquiv.apply_symm_apply]
  exact hb

/-- The probability bound needs no derivative off the two starting vectors. -/
theorem unbounded_source (hn : 0 < n) (h0 : U 0 s = s) (ns : ‖s‖ = 1) (nw : ‖w‖ = 1) :
    1 - ‖inner ℂ w ((U (searchTime n)).symm s)‖ ^ 2 ≤ (‖vs‖ + ‖vw‖)^2 / n := by
  have hu : ‖(U (searchTime n)).symm s‖ = 1 := by rw [LinearIsometryEquiv.norm_map,ns]
  have h := (target_loss nw hu (-I)).trans
    (pow_le_pow_left₀ (norm_nonneg _) (two_vector_distance U hs hw hn h0) 2)
  rwa [div_pow,Real.sq_sqrt (by positivity : 0 ≤ (n : ℝ))] at h

end Thread.Exposure
