import Harmonic
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-! The harmonic identity in §11, including its values at vanishing probabilities.
The second finite difference of the logarithmic coefficients is summable on
the whole closed disk. This permits passage to the circle before taking real parts. -/
noncomputable section
namespace Abilitesophi.Harmonic
open Finset Real Filter Topology

theorem weight_pos (k : ℕ) : 0 < weight k := by unfold weight; positivity

theorem rem_zero : Tendsto rem atTop (𝓝 0) := by
  refine squeeze_zero (fun k => by unfold rem; positivity) ?_
    tendsto_one_div_add_atTop_nhds_zero_nat
  intro k
  unfold rem
  apply one_div_le_one_div_of_le (by positivity)
  exact le_mul_of_one_le_right (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) k])

theorem weight_total : HasSum weight (1/2 : ℝ) := by
  apply (hasSum_iff_tendsto_nat_of_nonneg (fun k => (weight_pos k).le) _).mpr
  have h (r : ℕ) : ∑ j ∈ range r, weight j = 1/2 - rem r := by
    simpa [show rem 0 = 1/2 by norm_num [rem]] using consecutive 0 r
  simp_rw [h]
  simpa using (tendsto_const_nhds (x := (1/2:ℝ))).sub rem_zero

def polyTerm (k : ℕ) (z : ℂ) := (weight k : ℂ) * z^(k+2)

theorem poly_bound (k : ℕ) (z : ℂ) (hz : ‖z‖ ≤ 1) : ‖polyTerm k z‖ ≤ weight k := by
  rw [polyTerm,norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg (weight_pos k).le]
  exact mul_le_of_le_one_right (weight_pos k).le (pow_le_one₀ (norm_nonneg _) hz)

theorem poly_coefficient (k : ℕ) : (weight k : ℂ) =
    1 / (k+1:ℂ) - 2/(k+2:ℂ) + 1/(k+3:ℂ) := by
  suffices weight k = 1 / (k+1:ℝ) - 2/(k+2:ℝ) + 1/(k+3:ℝ) by
    rw [this]
    push_cast
    rfl
  unfold weight
  field_simp
  ring

theorem poly_inner (z : ℂ) (hz : ‖z‖ < 1) :
    z * (∑' k, polyTerm k z) =
      (z-1)^2 * (-Complex.log (1-z)) - z + 3*z^2/2 := by
  let L := -Complex.log (1-z)
  let a : ℕ → ℂ := fun k => z^k / k
  have h : HasSum a L := Complex.hasSum_taylorSeries_neg_log hz
  have h₁ : HasSum (fun k => a (k+1)) L := by
    simpa [a] using (hasSum_nat_add_iff' 1).mpr h
  have h₂ : HasSum (fun k => a (k+2)) (L-z) := by
    simpa [a,sum_range_succ] using (hasSum_nat_add_iff' 2).mpr h
  have h₃ : HasSum (fun k => a (k+3)) (L-(z + z^2/2)) := by
    simpa [a,sum_range_succ] using (hasSum_nat_add_iff' 3).mpr h
  have eq (k : ℕ) : z * polyTerm k z =
      z^2 * a (k+1) - (2*z)*a (k+2) + a (k+3) := by
    unfold polyTerm a
    rw [poly_coefficient]
    push_cast
    simp only [pow_add]
    ring
  rw [← tsum_mul_left]
  simp_rw [eq]
  rw [(((h₁.mul_left (z^2)).sub (h₂.mul_left (2*z))).add h₃).tsum_eq]
  unfold L
  ring

theorem poly_circle (z : ℂ) (hz : ‖z‖ = 1) (hs : (1-z) ∈ Complex.slitPlane) :
    z * (∑' k, polyTerm k z) =
      (z-1)^2 * (-Complex.log (1-z)) - z + 3*z^2/2 := by
  let B := Metric.ball (0:ℂ) 1
  let C := Metric.closedBall (0:ℂ) 1
  have hm : z ∈ C := by simpa [C,Metric.mem_closedBall] using hz.le
  have hn : NeBot (𝓝[B] z) := by
    apply mem_closure_iff_nhdsWithin_neBot.mp
    rw [show closure B = C by exact closure_ball _ (by norm_num : (1:ℝ) ≠ 0)]
    exact hm
  have hc : ContinuousOn (fun w => ∑' k, polyTerm k w) C := by
    apply continuousOn_tsum (f := polyTerm) _ weight_total.summable
    · intro k w hw
      exact poly_bound k w (by simpa [C,Metric.mem_closedBall] using hw)
    · intro k
      unfold polyTerm
      fun_prop
  have hl : ContinuousWithinAt (fun w => w * ∑' k, polyTerm k w) B z :=
    continuousWithinAt_id.mul ((hc z hm).mono Metric.ball_subset_closedBall)
  have hr : ContinuousAt (fun w : ℂ => (w-1)^2 * (-Complex.log (1-w)) - w + 3*w^2/2) z := by
    have ht : ContinuousAt (fun w : ℂ => Complex.log (1-w)) z :=
      (continuousAt_clog hs).comp (continuousAt_const.sub continuousAt_id)
    fun_prop
  apply tendsto_nhds_unique_of_eventuallyEq hl hr.continuousWithinAt
  filter_upwards [self_mem_nhdsWithin] with w hw
  exact poly_inner w (by simpa [B,Metric.mem_ball] using hw)

def angle (t : ℝ) : ℂ := Complex.exp ((↑(2*t):ℂ) * Complex.I)

theorem angle_norm (t : ℝ) : ‖angle t‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem angle_re (t : ℝ) (n : ℕ) : ((angle t)^n).re = 1 - 2*power t n := by
  rw [angle,← Complex.exp_nat_mul]
  have e : (n:ℂ) * ((↑(2*t):ℂ) * Complex.I) = (↑(2*(n*t)):ℂ) * Complex.I := by
    push_cast
    ring
  rw [e,Complex.exp_ofReal_mul_I_re,cos_two_mul_eq_one_sub,power]

theorem circle_real (z : ℂ) (hz : ‖z‖ = 1) (p : ℝ) (hp : 0 < p)
    (hr : z.re = 1-2*p) :
    (∑' k, polyTerm k z).re = 2*p*(log 4 + log p) + 1/2 - 3*p := by
  have hs : 1-z ∈ Complex.slitPlane := by
    left
    rw [Complex.sub_re,Complex.one_re,hr]
    linarith
  have hi := Complex.sq_norm_sub_sq_re z
  rw [hz,hr] at hi
  have hu : (z-1)^2 = (↑(-4*p):ℂ) * z := by
    apply Complex.ext <;> simp [sq,hr] <;> linarith only [hi]
  have hq := congrArg (fun v : ℂ => ‖v‖) hu
  have hl : ‖1-z‖^2 = 4*p := by
    change ‖(z-1)^2‖ = ‖_ * z‖ at hq
    rw [norm_pow,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_neg (by linarith),hz,
      norm_sub_rev] at hq
    linarith
  have hm : 2 * log ‖1-z‖ = log 4 + log p := by
    have hh := congrArg Real.log hl
    rw [Real.log_pow, Real.log_mul (by norm_num) hp.ne'] at hh
    exact_mod_cast hh
  have h : (∑' k, polyTerm k z) = (↑(4*p):ℂ)*Complex.log (1-z) - 1 + (↑(3/2:ℝ):ℂ)*z := by
    apply mul_left_cancel₀ (show z ≠ 0 by exact norm_ne_zero_iff.mp (by rw [hz]; norm_num))
    rw [poly_circle z hz hs,hu]
    push_cast
    ring
  rw [h]
  simp only [Complex.sub_re,Complex.add_re,Complex.one_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
    Complex.log_re,hr]
  rw [← hm]
  ring

theorem single_total (t : ℝ) :
    HasSum (fun k => weight k * power t (k+2))
      (-(sin t)^2 * log (sin t ^ 2) - (log 4 - 3/2) * sin t ^ 2) := by
  rcases eq_or_ne (sin t) 0 with h|h
  · have e (k : ℕ) : power t (k+2) = 0 := by
      have hb := power_le_square t (k+2)
      rw [h] at hb
      exact le_antisymm (by simpa using hb) (sq_nonneg _)
    simp [e,h]
  have hp : 0 < (sin t)^2 := sq_pos_of_ne_zero h
  have hz := angle_norm t
  have hr : (angle t).re = 1-2*(sin t)^2 := by
    simpa [power] using angle_re t 1
  have hs : Summable (fun k => polyTerm k (angle t)) :=
    Summable.of_norm_bounded weight_total.summable (fun k => poly_bound k _ hz.le)
  have hc := Complex.hasSum_re hs.hasSum
  rw [circle_real (angle t) hz _ hp hr] at hc
  have a := (weight_total.sub hc).mul_left (1/2)
  have he (k : ℕ) : 1/2 * (weight k - (polyTerm k (angle t)).re) =
      weight k * power t (k+2) := by
    simp only [polyTerm,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,angle_re]
    ring
  simp_rw [he] at a
  convert a using 1
  ring

theorem entropy_series {n : ℕ} (t : Fin n → ℝ) (hp : ∑ i, sin (t i)^2 = 1) :
    HasSum (energy t) ((∑ i, -(sin (t i))^2 * log (sin (t i)^2)) - (log 4 - 3/2)) := by
  have a := hasSum_sum (s := (univ : Finset (Fin n))) (fun i _ => single_total (t i))
  simp only [← mul_sum,sum_sub_distrib,hp,mul_one] at a
  exact a

def cut {n : ℕ} (t : Fin n → ℝ) (M : ℕ) :=
  log 4 - 3/2 + ∑ k ∈ range (M-1), energy t k

theorem uniform_error {n : ℕ} (t : Fin n → ℝ) (hp : ∑ i, sin (t i)^2 = 1)
    (M : ℕ) (hM : 1 ≤ M) :
    let S := ∑ i, -(sin (t i))^2 * log (sin (t i)^2)
    0 ≤ S - cut t M ∧ S - cut t M ≤ n / ((M:ℝ)*(M+1)) := by
  intro S
  let k := M-1
  have ha : HasSum (fun j => energy t (k+j)) (S-cut t M) := by
    have h := (hasSum_nat_add_iff' k).mpr (entropy_series t hp)
    simp_rw [add_comm _ k] at h
    unfold cut
    rw [← sub_sub]
    exact h
  have he : n * rem k = n / ((M:ℝ)*(M+1)) := by
    unfold rem k
    rw [Nat.cast_sub hM,Nat.cast_one]
    ring
  rw [← he]
  exact ⟨le_of_tendsto_of_tendsto' tendsto_const_nhds ha.tendsto_sum_nat
      (fun r => sum_nonneg (fun j _ => (band_bounds t (k+j) hp).1)),
    le_of_tendsto ha.tendsto_sum_nat (Eventually.of_forall (tail_bound t k))⟩

theorem limit_identity {n : ℕ} (t : Fin n → ℝ) (hp : ∑ i, sin (t i)^2 = 1) :
    Tendsto (cut t) atTop (𝓝 (∑ i, -(sin (t i))^2 * log (sin (t i)^2))) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  simpa [cut] using (tendsto_const_nhds (x := log 4 - 3/2)).add
    (entropy_series t hp).tendsto_sum_nat

theorem entropy_identity {n : ℕ} (t : Fin n → ℝ) (hp : ∑ i, sin (t i)^2 = 1) :
    (∑ i, -(sin (t i))^2 * log (sin (t i)^2)) = log 4 - 3/2 + ∑' k, energy t k := by
  rw [(entropy_series t hp).tsum_eq]
  ring

theorem uniform_limit (n : ℕ) :
    TendstoUniformlyOn (fun M (t : Fin n → ℝ) => cut t M)
      (fun t => ∑ i, -(sin (t i))^2 * log (sin (t i)^2)) atTop
      {t | ∑ i, sin (t i)^2 = 1} := by
  rw [Metric.uniformity_basis_dist.tendstoUniformlyOn_iff_of_uniformity]
  intro δ hd
  have he : Tendsto (fun M : ℕ => (n:ℝ) / ((M:ℝ)*(M+1))) atTop (𝓝 0) := by
    have a := (tendsto_const_nhds (x := (n:ℝ))).mul
      ((tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).mul
        tendsto_one_div_add_atTop_nhds_zero_nat)
    simpa only [mul_zero,one_mul,div_eq_mul_inv,mul_inv] using a
  filter_upwards [eventually_ge_atTop 1,he.eventually (gt_mem_nhds hd)] with M hm hb t ht
  obtain ⟨a,b⟩ := uniform_error t ht M hm
  rw [Real.dist_eq,abs_of_nonneg a]
  exact b.trans_lt hb

end Abilitesophi.Harmonic
