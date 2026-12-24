import ModeGap
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Module
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Effective two-level law

On the plane (x,y) the centered scaled Hamiltonian has rows (-d,h) and
(h,d). The transition law follows by adding two exact eigenmodes.
The final comparison uses an all-time upper estimate and one witness time.
-/

noncomputable section
open Real Filter Topology Set
open scoped InnerProductSpace
namespace Thread.TwoLevel

def omega (h d : ℝ) : ℝ := √(h^2 + d^2)

def envelope (h d : ℝ) : ℝ := (h / omega h d)^2

def probability (h d t : ℝ) : ℝ := envelope h d * sin (omega h d * t)^2

theorem omega_sq (h d : ℝ) : omega h d ^ 2 = h^2 + d^2 := by
  exact Real.sq_sqrt (by positivity)

theorem omega_pos {h : ℝ} (hh : 0 < h) (d : ℝ) : 0 < omega h d := by
  unfold omega
  positivity

theorem peak_time {h : ℝ} (hh : 0 < h) (d : ℝ) :
    probability h d (π/(2 * omega h d)) = envelope h d := by
  have ho := omega_pos hh d
  have he : omega h d * (π / (2 * omega h d)) = π/2 := by field_simp
  simp [probability, he]

theorem probability_le (h d t : ℝ) : probability h d t ≤ envelope h d :=
  mul_le_of_le_one_right (sq_nonneg _) (Real.sin_sq_le_one _)

section Plane
open Mode
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {K : E →L[ℂ] E} {x y : E} {h d : ℝ}

theorem square_on_plane
    (hx : K x = -(d : ℂ) • x + (h : ℂ) • y)
    (hy : K y = (h : ℂ) • x + (d : ℂ) • y) :
    K (K x) = ((omega h d : ℂ) ^ 2) • x := by
  rw [hx, map_add, map_smul, map_smul, hx, hy, ← Complex.ofReal_pow, omega_sq]
  push_cast
  module

theorem mode_phase (U : ℝ → E →ₗᵢ[ℂ] E) (hu : ∀ z, U 0 z = z)
    (hd : ∀ z t, HasDerivAt (fun s => U s z) (-Complex.I • U t (K z)) t)
    {a : ℝ} {q : E} (heig : K q = (a : ℂ) • q) {t : ℝ} (ht : 0 ≤ t) :
    U t q = rotate a (-t) • q := by
  have hm := quasimode_bound K U hu hd a q ht
  rw [Mode.residual, heig, sub_self, norm_zero, mul_zero] at hm
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hm)

theorem phase_difference (a t : ℝ) :
    rotate a (-t) - rotate (-a) (-t) = -2 * (sin (a*t) : ℂ) * Complex.I := by
  rw [rotate, rotate, Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I,
    neg_mul_neg, mul_neg, cos_neg, sin_neg, Complex.ofReal_neg]
  ring

/-- The output amplitude of the two-dimensional continuous-time evolution. -/
theorem transition (U : ℝ → E →ₗᵢ[ℂ] E) (hu : ∀ z, U 0 z = z)
    (hd : ∀ z t, HasDerivAt (fun s => U s z) (-Complex.I • U t (K z)) t)
    (hx : K x = -(d : ℂ) • x + (h : ℂ) • y)
    (hy : K y = (h : ℂ) • x + (d : ℂ) • y)
    (horth : ⟪y,x⟫_ℂ = 0) (hn : ‖y‖ = 1) (hh : 0 < h)
    {t : ℝ} (ht : 0 ≤ t) :
    ⟪y,U t x⟫_ℂ = -Complex.I * ((h / omega h d * sin (omega h d * t) : ℝ) : ℂ) := by
  let a := omega h d
  have ha : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (omega_pos hh d).ne'
  have hsq : K (K x) = ((a : ℂ)^2) • x := square_on_plane hx hy
  have hp : K (K x + (a : ℂ) • x) = (a : ℂ) • (K x + (a : ℂ) • x) := by
    rw [map_add, hsq, map_smul]
    module
  have hm : K (K x - (a : ℂ) • x) = ((-a : ℝ) : ℂ) • (K x - (a : ℂ) • x) := by
    rw [map_sub, hsq, map_smul, Complex.ofReal_neg]
    module
  have hbase : ⟪y,K x⟫_ℂ = (h : ℂ) := by
    rw [hx, inner_add_right, inner_smul_right, inner_smul_right, horth,
      inner_self_eq_norm_sq_to_K, hn]
    simp
  have eqp := congrArg (fun z => ⟪y,z⟫_ℂ) (mode_phase U hu hd hp ht)
  have eqm := congrArg (fun z => ⟪y,z⟫_ℂ) (mode_phase U hu hd hm ht)
  simp only [map_add, map_sub, map_smul, inner_add_right, inner_sub_right,
    inner_smul_right, horth, hbase, mul_zero, add_zero, sub_zero] at eqp eqm
  have he : 2 * (a : ℂ) * ⟪y,U t x⟫_ℂ =
      (rotate a (-t) - rotate (-a) (-t)) * (h : ℂ) := by
    linear_combination eqp - eqm
  rw [phase_difference] at he
  change ⟪y,U t x⟫_ℂ = -Complex.I * ((h / a * sin (a * t) : ℝ) : ℂ)
  rw [Complex.ofReal_mul, Complex.ofReal_div]
  apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (2 : ℂ) ≠ 0) ha)
  rw [he]
  field_simp

theorem transition_probability (U : ℝ → E →ₗᵢ[ℂ] E) (hu : ∀ z, U 0 z = z)
    (hd : ∀ z t, HasDerivAt (fun s => U s z) (-Complex.I • U t (K z)) t)
    (hx : K x = -(d : ℂ) • x + (h : ℂ) • y)
    (hy : K y = (h : ℂ) • x + (d : ℂ) • y)
    (horth : ⟪y,x⟫_ℂ = 0) (hn : ‖y‖ = 1) (hh : 0 < h)
    {t : ℝ} (ht : 0 ≤ t) : ‖⟪y,U t x⟫_ℂ‖^2 = probability h d t := by
  rw [transition U hu hd hx hy horth hn hh ht, norm_mul, norm_neg, Complex.norm_I,
    one_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow]
  rfl

end Plane

/-- Effective parameters before taking the limit. The sequence Δ already
contains the load difference divided by N^(3/2). -/
def hopping (N : ℕ) : ℝ := √(1 - 1 / (N : ℝ))
def bias (Δ : ℕ → ℝ) (N : ℕ) : ℝ := 1 / √(N : ℝ) + Δ N / 2

theorem hopping_pos {N : ℕ} (hN : 2 ≤ N) : 0 < hopping N := by
  have hn : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  unfold hopping
  apply Real.sqrt_pos_of_pos
  rw [sub_pos,div_lt_iff₀ (by linarith : 0 < (N : ℝ)),one_mul]
  exact hn

theorem hopping_limit : Tendsto hopping atTop (𝓝 1) := by
  have hi : Tendsto (fun N : ℕ => (N : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hs := ((tendsto_const_nhds (x := (1 : ℝ))).sub hi).sqrt
  unfold hopping
  simpa [one_div] using hs

variable {Δ : ℕ → ℝ} {δ : ℝ}

theorem bias_limit (hΔ : Tendsto Δ atTop (𝓝 δ)) :
    Tendsto (bias Δ) atTop (𝓝 (δ/2)) := by
  have hi : Tendsto (fun N : ℕ => (√(N : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  unfold bias
  simpa [one_div] using hi.add (hΔ.div_const 2)

theorem omega_limit (hΔ : Tendsto Δ atTop (𝓝 δ)) :
    Tendsto (fun n => omega (hopping n) (bias Δ n)) atTop (𝓝 (omega 1 (δ/2))) :=
  ((hopping_limit.pow 2).add ((bias_limit hΔ).pow 2)).sqrt

theorem envelope_limit (hΔ : Tendsto Δ atTop (𝓝 δ)) :
    Tendsto (fun n => envelope (hopping n) (bias Δ n)) atTop (𝓝 (envelope 1 (δ/2))) :=
  (hopping_limit.div (omega_limit hΔ) (omega_pos zero_lt_one _).ne').pow 2

theorem limiting_peak (δ : ℝ) : envelope 1 (δ/2) = 1 / (1 + δ^2/4) := by
  rw [envelope, div_pow, omega_sq]
  ring

/-- Continuity for any sequence of scaled reading times tending to τ. -/
theorem wave_limit (hΔ : Tendsto Δ atTop (𝓝 δ)) {t : ℕ → ℝ} {τ : ℝ}
    (ht : Tendsto t atTop (𝓝 τ)) :
    Tendsto (fun n => probability (hopping n) (bias Δ n) (t n))
      atTop (𝓝 (probability 1 (δ/2) τ)) := by
  have hs := Real.continuous_sin.continuousAt.tendsto.comp ((omega_limit hΔ).mul ht)
  exact (envelope_limit hΔ).mul (hs.pow 2)

/-- Transfer the effective two-state limit to a full transition probability
with a vanishing error at the stated scaled times. -/
theorem transfer_limit (hΔ : Tendsto Δ atTop (𝓝 δ)) {t : ℕ → ℝ} {τ : ℝ}
    (ht : Tendsto t atTop (𝓝 τ)) (P : ℕ → ℝ → ℝ)
    (he : Tendsto (fun n => P n (t n / √(n : ℝ)) -
      probability (hopping n) (bias Δ n) (t n)) atTop (𝓝 0)) :
    Tendsto (fun n => P n (t n / √(n : ℝ))) atTop (𝓝 (probability 1 (δ/2) τ)) := by
  have hm := he.add (wave_limit hΔ ht)
  simp only [sub_add_cancel, zero_add] at hm
  exact hm

/-- Supremum over physical times, including late returns. -/
def best (P : ℕ → ℝ → ℝ) (n : ℕ) : ℝ := sSup (P n '' Ici 0)

theorem all_time_limit (hΔ : Tendsto Δ atTop (𝓝 δ)) (P : ℕ → ℝ → ℝ)
    {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0))
    (hupper : ∀ᶠ n in atTop, ∀ t : ℝ, 0 ≤ t →
      P n t ≤ envelope (hopping n) (bias Δ n) + ε n)
    (hfixed : ∀ τ : ℝ, 0 ≤ τ → Tendsto (fun n => P n (τ / √(n : ℝ)) -
      probability (hopping n) (bias Δ n) τ) atTop (𝓝 0)) :
    Tendsto (best P) atTop (𝓝 (1 / (1 + δ^2/4))) := by
  let τ := π/(2 * omega 1 (δ/2))
  have ht : 0 ≤ τ := div_nonneg Real.pi_pos.le (mul_nonneg (by norm_num)
    (omega_pos zero_lt_one _).le)
  have hlo : Tendsto (fun n => P n (τ / √(n : ℝ))) atTop (𝓝 (envelope 1 (δ/2))) := by
    have h := transfer_limit hΔ (tendsto_const_nhds (x := τ)) P (hfixed τ ht)
    rw [show probability 1 (δ/2) τ = envelope 1 (δ/2) from peak_time zero_lt_one _] at h
    exact h
  have hhi := (envelope_limit hΔ).add hε
  rw [add_zero] at hhi
  rw [← limiting_peak]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi
  · filter_upwards [hupper] with n hup
    have hb : BddAbove (P n '' Ici 0) := by
      refine ⟨envelope (hopping n) (bias Δ n) + ε n, ?_⟩
      rintro _ ⟨t, h, rfl⟩
      exact hup t h
    exact le_csSup hb ⟨τ / √(n : ℝ), div_nonneg ht (sqrt_nonneg _), rfl⟩
  · filter_upwards [hupper] with n hup
    apply csSup_le (nonempty_Ici.image (P n))
    rintro _ ⟨t, h, rfl⟩
    exact hup t h

/-- Equal leading loads preserve probability one at the original search time. -/
theorem balanced : probability 1 (0 / 2) (π/2) = 1 := by
  have he : omega 1 0 = 1 := by simp [omega]
  simp [probability, envelope, he]

theorem critical_frequency (hδ : |δ| = 2 * √3) : omega 1 (δ/2) = 2 := by
  have he := congrArg (fun x => x^2) hδ
  rw [sq_abs, mul_pow, Real.sq_sqrt (by norm_num)] at he
  unfold omega
  rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by norm_num)]
  linarith

/-- At critical imbalance, the original readout misses, while the
earlier time attains the optimal quarter probability. -/
theorem critical_readings (hδ : |δ| = 2 * √3) :
    probability 1 (δ/2) (π/2) = 0 ∧
    probability 1 (δ/2) (π/4) = 1/4 ∧ envelope 1 (δ/2) = 1/4 := by
  have he := critical_frequency hδ
  have h₁ : 2 * (π/2) = π := by ring
  have h₂ : 2 * (π/4) = π/2 := by ring
  norm_num [probability, envelope, he, h₁, h₂, Real.sin_pi, Real.sin_pi_div_two]

theorem fixed_time_limit (hΔ : Tendsto Δ atTop (𝓝 δ)) (P : ℕ → ℝ → ℝ)
    (τ : ℝ)
    (he : Tendsto (fun n => P n (τ / √(n : ℝ)) -
      probability (hopping n) (bias Δ n) τ) atTop (𝓝 0)) :
    Tendsto (fun n => P n (τ / √(n : ℝ))) atTop (𝓝 (probability 1 (δ/2) τ)) :=
  transfer_limit hΔ (tendsto_const_nhds (x := τ)) P he

theorem critical_limits (hΔ : Tendsto Δ atTop (𝓝 δ)) (hδ : |δ| = 2 * √3)
    (P : ℕ → ℝ → ℝ) {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0))
    (hupper : ∀ᶠ n in atTop, ∀ t : ℝ, 0 ≤ t →
      P n t ≤ envelope (hopping n) (bias Δ n) + ε n)
    (hfixed : ∀ τ : ℝ, 0 ≤ τ → Tendsto (fun n => P n (τ / √(n : ℝ)) -
      probability (hopping n) (bias Δ n) τ) atTop (𝓝 0)) :
    Tendsto (fun n => P n ((π/2) / √(n : ℝ))) atTop (𝓝 0) ∧
    Tendsto (fun n => P n ((π/4) / √(n : ℝ))) atTop (𝓝 (1/4)) ∧
    Tendsto (best P) atTop (𝓝 (1/4)) := by
  obtain ⟨h₁,h₂,h₃⟩ := critical_readings hδ
  have t₁ := fixed_time_limit hΔ P (π/2) (hfixed _ (by positivity))
  have t₂ := fixed_time_limit hΔ P (π/4) (hfixed _ (by positivity))
  have t₃ := all_time_limit hΔ P hε hupper hfixed
  rw [h₁] at t₁
  rw [h₂] at t₂
  rw [← limiting_peak, h₃] at t₃
  exact ⟨t₁,t₂,t₃⟩

end Thread.TwoLevel
