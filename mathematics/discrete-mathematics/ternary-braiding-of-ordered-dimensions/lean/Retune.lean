import MarkedShift

/-! Compensation with changing Hilbert spaces. The estimator keeps the
marked source vector and a uniform bound on its exterior image. -/
noncomputable section
open Filter Asymptotics Topology Real
namespace Thread.Exposure
open Tails

def envelope (C m : ℝ) (n : ℕ) :=
  (√m + m) / ((n : ℝ)*((n : ℝ)-1)) +
  C*√m / (√(n:ℝ) * ((n : ℝ)-1)) + √m / ((n : ℝ)-1)

theorem envelope_limit {M : ℕ → ℝ} (C : ℝ)
    (hM : M =o[atTop] (fun n : ℕ => (n:ℝ)^2)) :
    Tendsto (fun n => envelope C (M n) n) atTop (𝓝 0) := by
  have hr := hM.tendsto_div_nhds_zero
  have hs : Tendsto (fun n => √(M n / (n:ℝ)^2)) atTop (𝓝 0) := by
    simpa using hr.sqrt
  have hi : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hj : Tendsto (fun n : ℕ => (√(n:ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have h := ((((hs.mul hi).add hr).add ((hs.const_mul C).mul hj)).add hs).div
    (hi.const_sub 1) (by norm_num : (1:ℝ) - 0 ≠ 0)
  rw [show ((0:ℝ)*0 + 0 + C*0*0 + 0)/(1-0) = 0 by ring] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop 2] with n hn
  have h2 : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : 0 < (n:ℝ) := by linarith
  have hn1 : 0 < (n:ℝ)-1 := by linarith
  have hrn : √(M n / (n:ℝ)^2) = √(M n) / (n:ℝ) := by
    rw [Real.sqrt_div' _ (sq_nonneg _),Real.sqrt_sq hn0.le]
  rw [Pi.div_apply,hrn,show 1 - (n:ℝ)⁻¹ = ((n:ℝ)-1)/n by field_simp]
  unfold envelope
  field_simp

/-- A single measured experiment, with the Hilbert space free to depend on n. -/
inductive Retuned (n : ℕ) (m C err p : ℝ) : Prop where
  | mk {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (H : E →L[ℂ] E) (s w h d : E) (hH : IsSelfAdjoint H)
    (hs : H s = (↑(Real.sqrt ↑n) : ℂ) • w +
       (↑(Real.sqrt ↑n) : ℂ)⁻¹ • (h - (↑m / ((n : ℂ)-1)) • w))
    (hw : H w = (↑(Real.sqrt ↑n) : ℂ) • s + h - (↑m / ((n : ℂ)-1)) • w)
    (hh : H h = (m : ℂ) • w + d - ((n : ℂ)-1) • h)
    (ns : ‖s‖ = 1) (nw : ‖w‖ = 1) (hm : 0 ≤ m)
    (nh : ‖h‖ = √m) (nd : ‖d‖ ≤ C * √m)
    (he : err = ‖evolution H hH (searchTime n) s - (-Complex.I) • w‖)
    (hp : p = ‖inner ℂ w (evolution H hH (searchTime n) s)‖ ^ 2)

theorem Retuned.estimate {n : ℕ} {m C err p : ℝ} (hn : 2 ≤ n) (h : Retuned n m C err p) :
    0 ≤ err ∧ err ≤ envelope C m n ∧ 1 - err^2 ≤ p ∧ p ≤ 1 := by
  obtain ⟨H,s,w,h,d,hH,hs,hw,hh,ns,nw,hm,nh,nd,rfl,rfl⟩ := h
  have hu : ‖evolution H hH (searchTime n) s‖ = 1 := by rw [LinearIsometryEquiv.norm_map,ns]
  refine ⟨norm_nonneg _, (compensation hn hH hs hw hh nw hm).trans ?_, ?_, ?_⟩
  · have h2 : (2:ℝ) ≤ n := by exact_mod_cast hn
    have hn1 : 0 < (n:ℝ)-1 := by linarith
    rw [nh,envelope]
    gcongr
  · linarith only [target_loss nw hu (-Complex.I)]
  · have hl := norm_inner_le_norm (𝕜 := ℂ) w (evolution H hH (searchTime n) s)
    rw [nw,hu,one_mul] at hl
    exact pow_le_one₀ (norm_nonneg _) hl

theorem retuned_limit {M err p : ℕ → ℝ} {C : ℝ}
    (hM : M =o[atTop] (fun n : ℕ => (n:ℝ)^2))
    (systems : ∀ᶠ n in atTop, Retuned n (M n) C (err n) (p n)) :
    Tendsto err atTop (𝓝 0) ∧ Tendsto p atTop (𝓝 1) := by
  have bounds := (eventually_ge_atTop 2).and systems
  have he : Tendsto err atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (envelope_limit C hM)
    · exact bounds.mono fun _ h => (h.2.estimate h.1).1
    · exact bounds.mono fun _ h => (h.2.estimate h.1).2.1
  have hl : Tendsto (fun n => 1 - err n ^ 2) atTop (𝓝 1) := by
    simpa using (he.pow 2).const_sub 1
  refine ⟨he,tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds ?_ ?_⟩
  · exact bounds.mono fun _ h => (h.2.estimate h.1).2.2.1
  · exact bounds.mono fun _ h => (h.2.estimate h.1).2.2.2

end Thread.Exposure
