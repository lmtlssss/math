import HalfCrossing

/-!
# Two or more coherent entrances

The two-pass comparison works for every number k ≥ 2 of equal entrances.
The three-entrance frequency is exactly twice the bare search frequency.
-/

noncomputable section
open Set Real
namespace Thread.Entrances

def frequency (k n : ℕ) : ℝ := √(((k : ℝ) + 1) * n)
def peak (k : ℕ) : ℝ := √((k : ℝ) / (k + 1))
def stopTime (k n : ℕ) : ℝ := π / (2 * frequency k n)
def headModulus (k n : ℕ) (t : ℝ) : ℝ := peak k * sin (frequency k n * t)
def firstFence (k n : ℕ) (t : ℝ) : ℝ :=
  peak k / frequency k n * (1 - cos (frequency k n * t))
def secondFence (k n : ℕ) (t : ℝ) : ℝ :=
  peak k / frequency k n * (t - sin (frequency k n * t) / frequency k n)

variable {k n : ℕ}

theorem three_double (n : ℕ) : frequency 3 n = 2 * √(n : ℝ) := by
  unfold frequency
  rw [Real.sqrt_mul (by positivity)]
  norm_num
  left; rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]
  norm_num

theorem double_iff (hn : 2 ≤ n) :
    frequency k n = 2 * √(n : ℝ) ↔ k = 3 := by
  refine ⟨fun h => ?_, fun hk => hk.symm ▸ three_double n⟩
  have e := congrArg (fun x : ℝ => x ^ 2) h
  dsimp [frequency] at e
  rw [Real.sq_sqrt (by positivity), mul_pow, Real.sq_sqrt (by positivity)] at e
  have hn' : 0 < n := by omega
  have hk : (k : ℝ) = 3 := by
    apply mul_right_cancel₀ (by positivity : (n : ℝ) ≠ 0)
    linarith
  exact_mod_cast hk

theorem frequency_pos (k : ℕ) (hn : 2 ≤ n) : 0 < frequency k n := by
  have : 0 < n := by omega
  unfold frequency
  positivity

theorem corrected_peak (k : ℕ) (hn : 2 ≤ n) :
    peak k - secondFence k n (stopTime k n) =
      peak k * (1 - (π/2 - 1) / (((k : ℝ) + 1) * n)) := by
  have hf := frequency_pos k hn
  have hangle : frequency k n * stopTime k n = π/2 := by
    unfold stopTime
    field_simp
  have hsq : frequency k n ^ 2 = ((k : ℝ) + 1) * n := Real.sq_sqrt (by positivity)
  rw [secondFence, hangle, sin_pi_div_two, stopTime, ← hsq]
  field_simp

/-- The endpoint modulus remains above .738 even at two heads and two vertices. -/
theorem uniform_margin (hk : 2 ≤ k) (hn : 2 ≤ n) :
    (738 : ℝ)/1000 < peak k - secondFence k n (stopTime k n) := by
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hpeak : (816 : ℝ)/1000 < peak k := by
    unfold peak
    rw [Real.lt_sqrt (by norm_num), lt_div_iff₀ (by positivity)]
    linarith
  have hm : 6 ≤ ((k : ℝ) + 1) * n := by nlinarith
  have hcorr : (π/2 - 1) / (((k : ℝ) + 1) * n) ≤ 571/6000 := by
    rw [div_le_iff₀ (by linarith : 0 < ((k : ℝ) + 1) * n)]
    linarith [Real.pi_lt_d4]
  rw [corrected_peak k hn]
  calc
    738 / 1000 < (816 / 1000) * (1 - 571/6000 : ℝ) := by norm_num
    _ ≤ _ := mul_le_mul hpeak.le (by linarith) (by norm_num) (by linarith)

theorem firstFence_deriv (k : ℕ) (hn : 2 ≤ n) (t : ℝ) :
    HasDerivAt (firstFence k n) (headModulus k n t) t := by
  have hf := frequency_pos k hn
  have hd : HasDerivAt (fun x => frequency k n * x) (frequency k n) t := by
    simpa using (hasDerivAt_id' t).const_mul (frequency k n)
  unfold firstFence headModulus
  convert (hd.cos.const_sub 1).const_mul (peak k / frequency k n) using 1
  field_simp

theorem secondFence_deriv (k : ℕ) (hn : 2 ≤ n) (t : ℝ) :
    HasDerivAt (secondFence k n) (firstFence k n t) t := by
  have hf := frequency_pos k hn
  have hd : HasDerivAt (fun x => frequency k n * x) (frequency k n) t := by
    simpa using (hasDerivAt_id' t).const_mul (frequency k n)
  unfold secondFence firstFence
  convert ((hasDerivAt_id' t).sub (hd.sin.div_const (frequency k n))).const_mul
    (peak k / frequency k n) using 1
  field_simp

section Paths
variable {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem crossing (hk : 2 ≤ k) (hn : 2 ≤ n) {d d' : ℝ → F} {e e' : ℝ → G}
    (hd : ∀ x, HasDerivAt d (d' x) x) (he : ∀ x, HasDerivAt e (e' x) x)
    (hd0 : d 0 = 0) (he0 : e 0 = 0)
    (h1 : ∀ t ∈ Icc 0 (stopTime k n), ‖d' t‖ ≤ headModulus k n t)
    (h2 : ∀ t ∈ Icc 0 (stopTime k n), ‖e' t‖ ≤ ‖d t‖)
    {a : ℝ → ℝ} (ha : ContinuousOn a (Icc 0 (stopTime k n))) (ha0 : a 0 = 0)
    (h3 : ∀ t ∈ Icc 0 (stopTime k n), |a t - headModulus k n t| ≤ ‖e t‖) :
    ∃ t ∈ Ioo 0 (stopTime k n), a t ^ 2 = 1/2 := by
  have hf := frequency_pos k hn
  have hT : 0 < stopTime k n := by unfold stopTime; positivity
  have ht : stopTime k n ∈ Icc 0 (stopTime k n) := ⟨hT.le, le_rfl⟩
  have hangle : frequency k n * stopTime k n = π/2 := by
    unfold stopTime
    field_simp
  have h := derivative_fence hd (firstFence_deriv k hn) hd0 (by simp [firstFence]) h1
  have hret := derivative_fence he (secondFence_deriv k hn) he0 (by simp [secondFence])
    (fun x hx => (h2 x hx).trans (h x hx)) _ ht
  have hfinal := (abs_le.mp ((h3 _ ht).trans hret)).1
  rw [headModulus, hangle, sin_pi_div_two, mul_one] at hfinal
  have haT : 738 / 1000 < a (stopTime k n) := by linarith [uniform_margin hk hn]
  exact intermediate_value_Ioo hT.le (ha.pow 2)
    ⟨by norm_num [Pi.pow_apply,ha0], by rw [Pi.pow_apply]; nlinarith⟩

/-- In particular the first-site reading is available with two entrances. -/
theorem two_heads (hn : 2 ≤ n) {d d' : ℝ → F} {e e' : ℝ → G}
    (hd : ∀ x, HasDerivAt d (d' x) x) (he : ∀ x, HasDerivAt e (e' x) x)
    (hd0 : d 0 = 0) (he0 : e 0 = 0)
    (h1 : ∀ t ∈ Icc 0 (stopTime 2 n), ‖d' t‖ ≤ headModulus 2 n t)
    (h2 : ∀ t ∈ Icc 0 (stopTime 2 n), ‖e' t‖ ≤ ‖d t‖)
    {a : ℝ → ℝ} (ha : ContinuousOn a (Icc 0 (stopTime 2 n))) (ha0 : a 0 = 0)
    (h3 : ∀ t ∈ Icc 0 (stopTime 2 n), |a t - headModulus 2 n t| ≤ ‖e t‖) :
    ∃ t ∈ Ioo 0 (stopTime 2 n), a t ^ 2 = 1/2 :=
  crossing (by decide : 2 ≤ 2) hn hd he hd0 he0 h1 h2 ha ha0 h3
end Paths

end Thread.Entrances
