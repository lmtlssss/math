import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The thread · local phase arithmetic

The Walsh multiplier is the product of one symmetric phase for each
two-element subset. We measure its argument in half-turns.
-/

noncomputable section

namespace Thread

open Real Finset

/-- A phase specified in units of π. -/
def wave (x : ℝ) : ℂ := Complex.exp (↑(x * π) * Complex.I)

/-- Number of half-turns for a site holding m labels, of which w are one. -/
def angle (n q m w : ℕ) : ℝ :=
  q * ((w : ℝ) * ((w : ℝ) - 1) / 4 - ((m : ℝ) - 1) * w / (4 * ((n : ℝ) - 1)))

/-- Total multiplier at that site. The tuning n persists after particle loss. -/
def phase (n q m w : ℕ) : ℂ := wave (angle n q m w)

theorem wave_add (x y : ℝ) : wave (x + y) = wave x * wave y := by
  simp [wave, add_mul, Complex.exp_add]

theorem wave_zero : wave 0 = 1 := by simp [wave]

theorem wave_neg (x : ℝ) : wave (-x) = (wave x)⁻¹ := by
  simp [wave, Complex.exp_neg]

theorem angle_choose (n q m w : ℕ) :
    angle n q m w =
      (q : ℝ) * ((w.choose 2 : ℝ) / 2 - ((m : ℝ) - 1) * w / (4 * ((n : ℝ) - 1))) := by
  rw [angle, Nat.cast_choose_two]
  ring

theorem wave_nat (x : ℕ) : wave x = (-1 : ℂ) ^ x := by
  unfold wave
  rw [Complex.ofReal_mul, Complex.ofReal_natCast, mul_assoc, Complex.exp_nat_mul,
    Complex.exp_pi_mul_I]

theorem phase_norm (n q m w : ℕ) : ‖phase n q m w‖ = 1 := by
  exact Complex.norm_exp_ofReal_mul_I _

theorem phase_zero (n q m : ℕ) : phase n q m 0 = 1 := by
  simp [phase, angle, wave_zero]

theorem phase_one (n q w : ℕ) (hw : w ≤ 1) : phase n q 1 w = 1 := by
  interval_cases w <;> simp [phase, angle, wave_zero]

theorem angle_step (n q m w : ℕ) (hn : 3 ≤ n) :
    angle n q m (w+2) = angle n q m w + (↑(q*w) : ℝ)
      + (q : ℝ) * ((n : ℝ) - m) / (2 * ((n : ℝ) - 1)) := by
  have hn' : 0 < (n : ℝ) - 1 := by
    have h : (3 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  unfold angle
  push_cast
  field_simp
  ring

theorem phase_step (n q m w : ℕ) (hn : 3 ≤ n) :
    phase n q m (w+2) = phase n q m w * (-1 : ℂ) ^ (q*w) *
      wave ((q : ℝ) * ((n : ℝ) - m) / (2 * ((n : ℝ) - 1))) := by
  unfold phase
  rw [angle_step n q m w hn, wave_add, wave_add, wave_nat]

theorem phase_step_full (n q w : ℕ) (hn : 3 ≤ n) :
    phase n q n (w+2) = phase n q n w * (-1 : ℂ) ^ (q*w) := by
  simp [phase_step n q n w hn, wave_zero]

theorem phase_even (n q w : ℕ) (hn : 3 ≤ n) (hw : Even w) :
    phase n q n w = 1 := by
  obtain ⟨k, rfl⟩ := hw
  induction k with
  | zero => exact phase_zero _ _ _
  | succ k ih =>
    rw [show k.succ + k.succ = k + k + 2 by omega, phase_step_full n q _ hn,
      ih, mul_add, pow_add, ← pow_two, ← pow_mul, mul_comm (q*k), pow_mul]
    norm_num

theorem phase_odd (n w : ℕ) (hn : 3 ≤ n) (hw : Odd w) :
    phase n 2 n w = -Complex.I := by
  obtain ⟨k, rfl⟩ := hw
  induction k with
  | zero =>
    have hn' : 0 < (n : ℝ) - 1 := by
      have h : (3 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    have h : angle n 2 n 1 = -(1 / 2) := by
      unfold angle
      push_cast
      field_simp
      ring
    change wave (angle n 2 n 1) = _
    rw [h, wave, show -(1 / 2) * π = -(π / 2) by ring, Complex.ofReal_neg,
      Complex.ofReal_div, Complex.ofReal_ofNat, neg_mul, Complex.exp_neg,
      Complex.exp_pi_div_two_mul_I, Complex.inv_I]
  | succ k ih =>
    rw [show 2*k.succ+1 = 2*k+1+2 by omega, phase_step_full n 2 _ hn, ih, pow_mul]
    norm_num

theorem phase_odd_ne_full (n : ℕ) (hn : 3 ≤ n) :
    phase n 1 n 1 ≠ phase n 1 n 3 := by
  change phase n 1 n 1 ≠ phase n 1 n (1+2)
  rw [phase_step_full n 1 1 hn]
  have h0 : phase n 1 n 1 ≠ 0 := Complex.exp_ne_zero _
  norm_num
  intro h
  apply h0
  linear_combination h / 2

theorem offset_bounds (n q m : ℕ) (hn : 3 ≤ n) (hq : q = 1 ∨ q = 2)
    (hm : 2 ≤ m) (hl : m < n) :
    (q : ℝ) * ((n : ℝ) - m) / (2 * ((n : ℝ) - 1)) ∈ Set.Ioo (0 : ℝ) 1 := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hl' : (m : ℝ) < n := by exact_mod_cast hl
  have hd : 0 < 2 * ((n : ℝ) - 1) := by linarith
  constructor
  · rw [lt_div_iff₀ hd]
    rcases hq with rfl | rfl <;> norm_num <;> linarith
  · rw [div_lt_iff₀ hd]
    rcases hq with rfl | rfl <;> norm_num <;> linarith

theorem wave_im_pos (x : ℝ) (hx : x ∈ Set.Ioo (0 : ℝ) 1) : 0 < (wave x).im := by
  rw [wave, Complex.exp_mul_I]
  simpa only [Complex.add_im, Complex.cos_ofReal_im, Complex.mul_I_im,
    Complex.sin_ofReal_re, zero_add] using Real.sin_pos_of_pos_of_lt_pi (mul_pos hx.1 Real.pi_pos)
    (show x * π < π by simpa using mul_lt_mul_of_pos_right hx.2 Real.pi_pos)

theorem phase_step_ne (n q m w : ℕ) (hn : 3 ≤ n) (hq : q = 1 ∨ q = 2)
    (hm : 2 ≤ m) (hl : m < n) : phase n q m w ≠ phase n q m (w+2) := by
  let x := (q : ℝ) * ((n : ℝ) - m) / (2 * ((n : ℝ) - 1))
  have hx : 0 < (wave x).im := wave_im_pos x (offset_bounds n q m hn hq hm hl)
  rw [phase_step n q m w hn, mul_assoc]
  intro h
  have h0 : phase n q m w ≠ 0 := Complex.exp_ne_zero _
  have h1 : (1 : ℂ) = (-1 : ℂ) ^ (q*w) * wave x := mul_left_cancel₀ h0 (by rwa [mul_one])
  have h2 := congrArg Complex.im h1
  rcases Nat.even_or_odd (q*w) with he | ho
  · rw [he.neg_one_pow] at h2
    simp at h2
    linarith
  · rw [ho.neg_one_pow] at h2
    simp at h2
    linarith

theorem phase_even_ne (n q m : ℕ) (hn : 3 ≤ n) (hq : q = 1 ∨ q = 2)
    (hm : 2 ≤ m) (hl : m < n) : phase n q m 0 ≠ phase n q m 2 :=
  phase_step_ne n q m 0 hn hq hm hl

theorem phase_odd_ne (n q m : ℕ) (hn : 3 ≤ n) (hq : q = 1 ∨ q = 2)
    (hm : 2 ≤ m) (hl : m < n) : phase n q m 1 ≠ phase n q m 3 :=
  phase_step_ne n q m 1 hn hq hm hl


/-! ## Counting the phase of every unordered pair -/

variable {ι : Type*} [DecidableEq ι]

private theorem sum_pairs_insert (s : Finset ι) (x : ι) (hx : x ∉ s)
    (f : Finset ι → ℝ) :
    ∑ p ∈ (insert x s).powersetCard 2, f p =
      ∑ p ∈ s.powersetCard 2, f p + ∑ y ∈ s, f {x,y} := by
  have hdis : Disjoint (s.powersetCard 2) ((s.powersetCard 1).image (insert x)) := by
    rw [Finset.disjoint_left]
    intro p hp hp'
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hp'
    exact hx ((Finset.mem_powersetCard.mp hp).1 (Finset.mem_insert_self _ _))
  have hi : Set.InjOn (fun t : Finset ι => insert x t) (↑(s.powersetCard 1) : Set (Finset ι)) := by
    intro p hp q hq heq
    have hp' : x ∉ p := fun hx' => hx ((Finset.mem_powersetCard.mp hp).1 hx')
    have hq' : x ∉ q := fun hx' => hx ((Finset.mem_powersetCard.mp hq).1 hx')
    simpa [hp', hq'] using congrArg (fun t : Finset ι => t.erase x) heq
  rw [Finset.powersetCard_succ_insert hx 1, Finset.sum_union hdis,
    Finset.sum_image hi, Finset.powersetCard_one, Finset.sum_map]
  rfl

/-- Symmetric gate, indexed by two Walsh bits. -/
def gate (n q : ℕ) (r s : Bool) : ℂ := wave
  ((q : ℝ) * ((r.toNat : ℝ) * s.toNat / 2 -
    ((r.toNat : ℝ) + s.toNat) / (4 * ((n : ℝ) - 1))))

theorem gate_symm (n q : ℕ) (r s : Bool) : gate n q r s = gate n q s r := by
  unfold gate
  rw [mul_comm (r.toNat : ℝ), add_comm (r.toNat : ℝ)]

private theorem angle_pair (n q : ℕ) (w : ι → Bool) (x y : ι) (hne : x ≠ y) :
    angle n q 2 (({x, y} : Finset ι).filter (fun i => w i = true)).card =
    (q : ℝ) * (((w x).toNat : ℝ) * (w y).toNat / 2 -
      (((w x).toNat : ℝ) + (w y).toNat) / (4 * ((n : ℝ) - 1))) := by
  cases hx : w x <;> cases hy : w y <;>
    norm_num [angle, Finset.filter_insert, Finset.filter_singleton, hx, hy, hne]

theorem phase_pair (n q : ℕ) (w : ι → Bool) (x y : ι) (hne : x ≠ y) :
    phase n q 2 (({x, y} : Finset ι).filter (fun i => w i = true)).card =
    gate n q (w x) (w y) := by
  rw [phase, angle_pair n q w x y hne]
  rfl

omit [DecidableEq ι] in
private theorem weight_sum (s : Finset ι) (w : ι → Bool) :
    ∑ i ∈ s, ((w i).toNat : ℝ) = (s.filter (fun i => w i = true)).card := by
  rw [← Finset.sum_boole]
  refine Finset.sum_congr rfl ?_
  intro i _
  cases w i <;> simp

theorem angle_pairs (n q : ℕ) (s : Finset ι) (w : ι → Bool) :
    ∑ p ∈ s.powersetCard 2, angle n q 2 (p.filter (fun i => w i = true)).card =
    angle n q s.card (s.filter (fun i => w i = true)).card := by
  induction s using Finset.induction_on with
  | empty =>
    have h : (∅ : Finset ι).powersetCard 2 = ∅ := Finset.powersetCard_eq_empty.mpr (by simp)
    simp [h, angle]
  | @insert x s hx ih =>
    rw [sum_pairs_insert s x hx, ih]
    have he :
        ∑ y ∈ s, angle n q 2 (({x, y} : Finset ι).filter (fun i => w i = true)).card =
        ∑ y ∈ s, (q : ℝ) * (((w x).toNat : ℝ) * (w y).toNat / 2 -
          (((w x).toNat : ℝ) + (w y).toNat) / (4 * ((n : ℝ) - 1))) := by
      refine Finset.sum_congr rfl ?_
      intro y hy
      exact angle_pair n q w x y (fun h => hx (h.symm ▸ hy))
    rw [he, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_div,
      ← Finset.mul_sum, ← Finset.sum_div, Finset.sum_add_distrib,
      Finset.sum_const, nsmul_eq_mul, weight_sum, Finset.card_insert_of_notMem hx,
      Finset.filter_insert]
    have hf : x ∉ s.filter (fun i => w i = true) := fun h => hx (Finset.mem_filter.mp h).1
    cases hw : w x <;> simp [angle, hf] <;> ring

private theorem wave_sum {α : Type*} (s : Finset α) (f : α → ℝ) :
    wave (∑ i ∈ s, f i) = ∏ i ∈ s, wave (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [wave_zero]
  | insert x s hx ih => rw [sum_insert hx, prod_insert hx, wave_add, ih]

/-- Multiplying exactly once for each unordered pair gives the site multiplier. -/
theorem phase_pairs (n q : ℕ) (s : Finset ι) (w : ι → Bool) :
    ∏ p ∈ s.powersetCard 2, phase n q 2 (p.filter (fun i => w i = true)).card =
    phase n q s.card (s.filter (fun i => w i = true)).card := by
  unfold phase
  rw [← wave_sum, angle_pairs]

end Thread
