import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity

/-!
# Three entrances and the first crossing

In an interaction frame, the first error path has speed bounded by the
uncoupled entrance modulus. The second has speed bounded by the norm
of the first error. Two applications of the mean-value fence give the
exact integral envelope with no differentiability condition on a norm.
-/

noncomputable section
open Set Real
namespace Thread

def crossEnd (n : ℕ) : ℝ := π / (4 * √(n : ℝ))

def cutAmp (n : ℕ) (t : ℝ) : ℝ :=
  √3 / 2 * sin (2 * √(n : ℝ) * t)

def leakBound (n : ℕ) (t : ℝ) : ℝ :=
  √3 / (4 * √(n : ℝ)) * (1 - cos (2 * √(n : ℝ) * t))

def returnBound (n : ℕ) (t : ℝ) : ℝ :=
  √3 / (4 * √(n : ℝ)) * (t - sin (2 * √(n : ℝ) * t) / (2 * √(n : ℝ)))

def clockError (n : ℕ) : ℝ :=
  √3 * (π / 2 - 1) / (8 * n)

variable {n : ℕ}

theorem crossEnd_pos (hn : 2 ≤ n) : 0 < crossEnd n := by
  have : 0 < n := by omega
  unfold crossEnd
  positivity

theorem cutAngle_end (hn : 2 ≤ n) :
    2 * √(n : ℝ) * crossEnd n = π / 2 := by
  have : 0 < n := by omega
  have h : 0 < √(n : ℝ) := by positivity
  unfold crossEnd
  field_simp
  ring

theorem cutAmp_end (hn : 2 ≤ n) : cutAmp n (crossEnd n) = √3 / 2 := by
  rw [cutAmp, cutAngle_end hn, sin_pi_div_two, mul_one]

theorem cutAmp_nonneg (hn : 2 ≤ n) {x : ℝ} (hx : x ∈ Icc 0 (crossEnd n)) :
    0 ≤ cutAmp n x := by
  have hlo := hx.1
  have hhi : 2 * √(n : ℝ) * x ≤ π :=
    calc
      _ ≤ 2 * √(n : ℝ) * crossEnd n := by gcongr; exact hx.2
      _ = π / 2 := cutAngle_end hn
      _ ≤ π := by linarith [pi_pos]
  exact mul_nonneg (by positivity) (sin_nonneg_of_nonneg_of_le_pi (by positivity) hhi)

theorem leakBound_deriv (hn : 2 ≤ n) (t : ℝ) :
    HasDerivAt (leakBound n) (cutAmp n t) t := by
  have : 0 < n := by omega
  have h : 0 < √(n : ℝ) := by positivity
  have hd : HasDerivAt (fun x : ℝ => 2 * √(n : ℝ) * x) (2 * √(n : ℝ)) t := by
    simpa using (hasDerivAt_id' t).const_mul (2 * √(n : ℝ))
  unfold leakBound cutAmp
  convert (hd.cos.const_sub 1).const_mul (√3 / (4 * √(n : ℝ))) using 1
  field_simp
  ring

theorem returnBound_deriv (hn : 2 ≤ n) (t : ℝ) :
    HasDerivAt (returnBound n) (leakBound n t) t := by
  have : 0 < n := by omega
  have h : 0 < √(n : ℝ) := by positivity
  have hd : HasDerivAt (fun x : ℝ => 2 * √(n : ℝ) * x) (2 * √(n : ℝ)) t := by
    simpa using (hasDerivAt_id' t).const_mul (2 * √(n : ℝ))
  unfold returnBound leakBound
  convert ((hasDerivAt_id' t).sub (hd.sin.div_const (2 * √(n : ℝ)))).const_mul
    (√3 / (4 * √(n : ℝ))) using 1
  field_simp

theorem returnBound_end (hn : 2 ≤ n) :
    returnBound n (crossEnd n) = clockError n := by
  have hn' : 0 < n := by omega
  have h : 0 < √(n : ℝ) := by positivity
  rw [returnBound, cutAngle_end hn, sin_pi_div_two]
  unfold clockError crossEnd
  field_simp
  rw [Real.sq_sqrt (by positivity : 0 ≤ (n : ℝ))]
  ring

theorem returnBound_le (hn : 2 ≤ n) {x : ℝ} (hx : x ≤ crossEnd n) :
    returnBound n x ≤ clockError n := by
  have hm : Monotone (returnBound n) := by
    apply monotone_of_deriv_nonneg
    · exact fun t => (returnBound_deriv hn t).differentiableAt
    · intro t
      rw [(returnBound_deriv hn t).deriv, leakBound]
      exact mul_nonneg (by positivity) (sub_nonneg.mpr (cos_le_one _))
  exact (hm hx).trans_eq (returnBound_end hn)

theorem margin_804 (hn : 2 ≤ n) : (804 : ℝ)/1000 < √3/2 - clockError n := by
  have h3 : (1732 : ℝ) / 1000 < √3 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have he : clockError n ≤ √3 / 28 := by
    unfold clockError
    rw [div_le_iff₀ (by linarith : 0 < 8 * (n : ℝ))]
    nlinarith [Real.pi_lt_d4, mul_nonneg (Real.sqrt_nonneg 3) (sub_nonneg.mpr hn'),
      mul_nonneg (Real.sqrt_nonneg 3) (sub_nonneg.mpr Real.pi_lt_d4.le)]
  linarith

section Comparison

variable {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Norm comparison against an explicit scalar primitive. -/
theorem derivative_fence {f f' : ℝ → F} {B B' : ℝ → ℝ} {T : ℝ}
    (hf : ∀ x, HasDerivAt f (f' x) x) (hB : ∀ x, HasDerivAt B (B' x) x)
    (hf0 : f 0 = 0) (hB0 : B 0 = 0) (h : ∀ t ∈ Icc 0 T, ‖f' t‖ ≤ B' t) :
    ∀ t ∈ Icc 0 T, ‖f t‖ ≤ B t := by
  intro t ht
  exact image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (fun x _ => (hf x).continuousAt.continuousWithinAt)
    (fun x _ => (hf x).hasDerivWithinAt)
    (by rw [hf0, hB0, norm_zero]) hB
    (fun x hx => h x ⟨hx.1, hx.2.le⟩) ht

/-- Two successive comparison steps, with the full time dependence retained. -/
theorem two_pass_bound (hn : 2 ≤ n) {d d' : ℝ → F} {e e' : ℝ → G}
    (hd : ∀ x, HasDerivAt d (d' x) x) (he : ∀ x, HasDerivAt e (e' x) x)
    (hd0 : d 0 = 0) (he0 : e 0 = 0)
    (h1 : ∀ t ∈ Icc 0 (crossEnd n), ‖d' t‖ ≤ cutAmp n t)
    (h2 : ∀ t ∈ Icc 0 (crossEnd n), ‖e' t‖ ≤ ‖d t‖) :
    ∀ t ∈ Icc 0 (crossEnd n), ‖e t‖ ≤ returnBound n t := by
  have h := derivative_fence hd (leakBound_deriv hn) hd0 (by simp [leakBound]) h1
  exact derivative_fence he (returnBound_deriv hn) he0 (by simp [returnBound])
    (fun t ht => (h2 t ht).trans (h t ht))

end Comparison

theorem half_crossing (hn : 2 ≤ n) {a : ℝ → ℝ}
    (ha : ContinuousOn a (Icc 0 (crossEnd n))) (ha0 : a 0 = 0)
    (haT : |a (crossEnd n) - cutAmp n (crossEnd n)| ≤ clockError n) :
    ∃ t ∈ Ioo 0 (crossEnd n), a t ^ 2 = 1/2 := by
  have hT : 804 / 1000 < a (crossEnd n) := by
    rw [cutAmp_end hn] at haT
    linarith [(abs_le.mp haT).1, margin_804 hn]
  exact intermediate_value_Ioo (crossEnd_pos hn).le (ha.pow 2)
    ⟨by norm_num [Pi.pow_apply,ha0], by rw [Pi.pow_apply]; nlinarith [sq_nonneg (a (crossEnd n) - 804/1000)]⟩

/-- A uniform approximate setting. The bound holds for either sign of the clock error. -/
theorem readout_error {a b ε : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1)
    (h : |a - b| ≤ ε) (hc : b ^ 2 = 1/2) :
    (1 - 2 * a ^ 2) ^ 2 ≤ 16 * ε ^ 2 := by
  have hsum : |a + b| ≤ 2 := by linarith [abs_add_le a b]
  have hdiff : |a ^ 2 - b ^ 2| ≤ ε * 2 := by
    rw [sq_sub_sq, abs_mul, mul_comm |a + b|]
    exact mul_le_mul h hsum (abs_nonneg _) ((abs_nonneg _).trans h)
  have hs := pow_le_pow_left₀ (abs_nonneg _) hdiff 2
  rw [sq_abs, hc] at hs
  nlinarith

/-- Explicit time giving exactly one half in the cut problem. -/
def nominalTime (n : ℕ) : ℝ :=
  arcsin (√(2/3)) / (2 * √(n : ℝ))

theorem nominalTime_mem (hn : 2 ≤ n) : nominalTime n ∈ Icc 0 (crossEnd n) := by
  have hn' : 0 < n := by omega
  have h : 0 < √(n : ℝ) := by positivity
  refine ⟨div_nonneg (arcsin_nonneg.mpr (by positivity)) (by positivity), ?_⟩
  unfold nominalTime
  rw [div_le_iff₀ (by positivity : 0 < 2 * √(n : ℝ)), mul_comm (crossEnd n), cutAngle_end hn]
  exact arcsin_le_pi_div_two _

theorem nominalTime_half (hn : 2 ≤ n) : cutAmp n (nominalTime n) ^ 2 = 1/2 := by
  have hn' : 0 < n := by omega
  have h : 0 < √(n : ℝ) := by positivity
  have hx : √(2/3) ≤ 1 := by
    rw [Real.sqrt_le_iff]
    norm_num
  rw [cutAmp, nominalTime, mul_div_cancel₀ _ (by positivity : 2 * √(n : ℝ) ≠ 0),
    sin_arcsin (by linarith [Real.sqrt_nonneg (2/3)]) hx, mul_pow, div_pow,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2/3)]
  norm_num

theorem nominal_readout_error (hn : 2 ≤ n) {a : ℝ → ℝ}
    (ha : |a (nominalTime n)| ≤ 1)
    (h : ∀ t ∈ Icc 0 (crossEnd n), |a t - cutAmp n t| ≤ returnBound n t) :
    (1 - 2 * a (nominalTime n) ^ 2) ^ 2 ≤ 16 * clockError n ^ 2 := by
  have ht := nominalTime_mem hn
  have hhalf := nominalTime_half hn
  apply readout_error ha _ ((h _ ht).trans (returnBound_le hn ht.2)) hhalf
  rw [abs_of_nonneg (cutAmp_nonneg hn ht)]
  nlinarith [sq_nonneg (cutAmp n (nominalTime n) - 1)]

/-- The two derivative bounds in the interaction frame imply the exact crossing. -/
theorem crossing_from_paths {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (hn : 2 ≤ n) {d d' : ℝ → F} {e e' : ℝ → G}
    (hd : ∀ x, HasDerivAt d (d' x) x) (he : ∀ x, HasDerivAt e (e' x) x)
    (hd0 : d 0 = 0) (he0 : e 0 = 0)
    (h1 : ∀ t ∈ Icc 0 (crossEnd n), ‖d' t‖ ≤ cutAmp n t)
    (h2 : ∀ t ∈ Icc 0 (crossEnd n), ‖e' t‖ ≤ ‖d t‖)
    {a : ℝ → ℝ} (ha : ContinuousOn a (Icc 0 (crossEnd n))) (ha0 : a 0 = 0)
    (h3 : ∀ t ∈ Icc 0 (crossEnd n), |a t - cutAmp n t| ≤ ‖e t‖) :
    ∃ t ∈ Ioo 0 (crossEnd n), a t ^ 2 = 1/2 := by
  have ht : crossEnd n ∈ Icc 0 (crossEnd n) := ⟨(crossEnd_pos hn).le, le_rfl⟩
  have he' := two_pass_bound hn hd he hd0 he0 h1 h2 _ ht
  exact half_crossing hn ha ha0 ((h3 _ ht).trans (he'.trans_eq (returnBound_end hn)))

end Thread
