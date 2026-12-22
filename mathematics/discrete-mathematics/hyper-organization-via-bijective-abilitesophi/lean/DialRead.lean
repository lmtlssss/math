import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.InnerProductSpace.PiL2
import Grid
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
noncomputable section
namespace Abilitesophi.Dial
open Finset Real
open scoped ComplexConjugate

/-- A point on the unit circle at angle t. -/
def ph (t : ℝ) : ℂ := Complex.exp ((t:ℂ) * Complex.I)
theorem ph_norm (t : ℝ) : ‖ph t‖ = 1 := by simp [ph, Complex.norm_exp_mul_I]
theorem ph_add (t u : ℝ) : ph (t + u) = ph t * ph u := by
  simp [ph, add_mul, Complex.exp_add]
theorem ph_period (t : ℝ) : ph (t + 2 * π) = ph t := by
  rw [ph_add]
  simp [ph, Complex.exp_two_pi_mul_I]

theorem chord (t : ℝ) : ‖ph (2*t) - 1‖ = 2 * |sin t| := by
  have e : ph (2*t) - 1 = ph t * (ph t - ph (-t)) := by
    rw [mul_sub, ← ph_add, ← ph_add, add_neg_cancel, two_mul]
    simp [ph]
  have g : ph t - ph (-t) = 2 * ((sin t:ℂ) * Complex.I) := by
    simp only [ph, Complex.exp_mul_I, Complex.ofReal_neg, Complex.sin_neg, Complex.cos_neg,
      Complex.ofReal_sin]
    ring
  rw [e,g,norm_mul,ph_norm,one_mul,norm_mul,norm_mul,Complex.norm_I,mul_one]
  rw [Complex.norm_real, Real.norm_eq_abs]
  norm_num

theorem chord_lower {M : ℕ} (hm : 0 < M) {b : ℝ} (hb : |b| ≤ M/2) :
    4 * |b| / M ≤ ‖ph (2 * (π*b/M)) - 1‖ := by
  have hp : (0:ℝ) < M := by exact_mod_cast hm
  have s : |π*b/M| ≤ π/2 := by
    rw [abs_div,abs_mul,abs_of_pos Real.pi_pos,abs_of_pos hp]
    field_simp
    linarith
  have e : sin |π*b/M| ≤ |sin (π*b/M)| := by
    rcases le_total 0 (π*b/M) with h|h
    · rw [abs_of_nonneg h]
      exact le_abs_self _
    · rw [abs_of_nonpos h, Real.sin_neg]
      exact neg_le_abs _
  have u := (Real.mul_le_sin (abs_nonneg _) s).trans e
  rw [abs_div,abs_mul,abs_of_pos Real.pi_pos,abs_of_pos hp] at u
  rw [chord]
  convert mul_le_mul_of_nonneg_left u (by norm_num : (0:ℝ) ≤ 2) using 1
  field_simp
  ring

def amplitude (M : ℕ) (b : ℝ) : ℂ := (∑ j ∈ range M, ph (2 * (π*b/M)) ^ j) / M

theorem amplitude_bound {M : ℕ} (hm : 0 < M) {b : ℝ}
    (hb : |b| ≤ M/2) (hn : 0 < |b|) :
    ‖amplitude M b‖ ^ 2 ≤ 1 / (4 * |b|^2) := by
  have hp : (0:ℝ) < M := by exact_mod_cast hm
  let z := ph (2 * (π*b/M))
  have h : ‖(∑ j ∈ range M, z ^ j)‖ * (4 * |b| / M) ≤ 2 := by
    apply le_trans (mul_le_mul_of_nonneg_left (chord_lower hm hb) (norm_nonneg _))
    change _ * ‖z - 1‖ ≤ 2
    rw [← norm_mul, geom_sum_mul]
    apply le_trans (norm_sub_le _ _)
    simp only [z,norm_pow,ph_norm,one_pow,norm_one]
    norm_num
  have h' : ‖amplitude M b‖ ≤ 1 / (2*|b|) := by
    rw [amplitude,norm_div, Complex.norm_natCast]
    change ‖∑ j ∈ range M, z^j‖ / M ≤ _
    field_simp at h ⊢
    linarith
  refine le_trans (pow_le_pow_left₀ (norm_nonneg _) h' 2) ?_
  rw [div_pow, one_pow, mul_pow]
  norm_num


variable {M : ℕ}


def wrap (M : ℕ) (x : ℝ) (k : ℕ) : ℝ :=
  if x - k < -(M:ℝ)/2 then x - k + M else x - k

def decode (M : ℕ) (k : ℕ) : ℝ :=
  if (k:ℝ) ≤ 5*M/8 then min (k:ℝ) (M/4) else 0

theorem residual {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ M/4) {k : ℕ} (hk : k < M) :
    |wrap M x k| ≤ M/2 := by
  have h : (k:ℝ) < M := by exact_mod_cast hk
  have h' : (0:ℝ) ≤ k := by positivity
  unfold wrap
  split <;> rw [abs_le] <;> constructor <;> linarith

theorem projection {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ M/4) {k : ℕ} (hk : k < M) :
    |decode M k - x| ≤ |wrap M x k| := by
  have h : (k:ℝ) < M := by exact_mod_cast hk
  unfold decode wrap
  split
  next h₁ =>
    rcases le_total (k:ℝ) ((M:ℝ)/4) with h₂|h₂
    · rw [ite_eq_right (by linarith : ¬ x - k < -(M:ℝ)/2), min_eq_left h₂, abs_sub_comm]
    · rw [min_eq_right h₂, abs_of_nonneg (by linarith : 0 ≤ (M:ℝ)/4 - x)]
      split
      · exact le_trans (by linarith) (le_abs_self _)
      · exact le_trans (by linarith) (neg_le_abs _)
  next h₁ =>
    rw [zero_sub, abs_neg, abs_of_nonneg hx]
    split
    · exact le_trans (by linarith) (le_abs_self _)
    · exact le_trans (by linarith) (neg_le_abs _)

theorem apart (x : ℝ) {j k : ℕ} (hj : j < M) (hk : k < M)
    (h : |wrap M x j - wrap M x k| < 1) : j = k := by
  rw [abs_lt] at h
  have j' : (j:ℝ)+1 ≤ M := by exact_mod_cast hj
  have k' : (k:ℝ)+1 ≤ M := by exact_mod_cast hk
  have hj' : (0:ℝ) ≤ j := by positivity
  have hk' : (0:ℝ) ≤ k := by positivity
  unfold wrap at h
  split_ifs at h
  all_goals
    rcases lt_trichotomy j k with h₁|e|h₁
    · have : (j:ℝ)+1 ≤ k := by exact_mod_cast h₁
      linarith
    · exact e
    · have : (k:ℝ)+1 ≤ j := by exact_mod_cast h₁
      linarith

def shell (M : ℕ) (x : ℝ) (k : ℕ) : Bool × ℕ :=
  (decide (0 ≤ wrap M x k), ⌊|wrap M x k|⌋₊ - 10)

theorem shell_inj (x : ℝ) {S : Finset ℕ}
    (hS : ∀ k ∈ S, k < M ∧ 10 ≤ |wrap M x k|) : Set.InjOn (shell M x) S := by
  intro j hj k hk e
  obtain ⟨hj',h₁⟩ := hS j hj
  obtain ⟨hk',h₂⟩ := hS k hk
  refine apart x hj' hk' ?_
  unfold shell at e
  simp only [Prod.mk.injEq,decide_eq_decide] at e
  have nj : 10 ≤ ⌊|wrap M x j|⌋₊ := Nat.le_floor (by norm_num; exact h₁)
  have nk : 10 ≤ ⌊|wrap M x k|⌋₊ := Nat.le_floor (by norm_num; exact h₂)
  have eq : ⌊|wrap M x j|⌋₊ = ⌊|wrap M x k|⌋₊ := by omega
  have ltj := Nat.lt_floor_add_one |wrap M x j|
  have ltk := Nat.lt_floor_add_one |wrap M x k|
  have lej := Nat.floor_le (abs_nonneg (wrap M x j))
  have lek := Nat.floor_le (abs_nonneg (wrap M x k))
  rw [eq] at ltj lej
  rw [abs_lt]
  by_cases hj₀ : 0 ≤ wrap M x j
  · have hk₀ := e.1.mp hj₀
    rw [abs_of_nonneg hj₀] at ltj lej
    rw [abs_of_nonneg hk₀] at ltk lek ltj lej
    constructor <;> linarith
  · have hk₀ : wrap M x k ≤ 0 := le_of_not_ge (mt e.1.mpr hj₀)
    rw [abs_of_nonpos (le_of_not_ge hj₀)] at ltj lej
    rw [abs_of_nonpos hk₀] at ltk lek ltj lej
    constructor <;> linarith


def cut (i : ℕ) : ℝ := 1 / (4 * ((i:ℝ)+9))
def wt (i : ℕ) : ℝ := cut i - cut (i+1)

theorem wt_nonneg (i : ℕ) : 0 ≤ wt i := by
  unfold wt cut
  rw [sub_nonneg]
  apply one_div_le_one_div_of_le (by positivity)
  push_cast
  linarith

theorem shell_weight (u : ℝ) (hu : 10 ≤ |u|) :
    1 / (4 * |u| ^ 2) ≤ wt (⌊|u|⌋₊ - 10) := by
  let k := ⌊|u|⌋₊ - 10
  have hk : (k:ℝ) + 10 ≤ |u| := by
    have hn : 10 ≤ ⌊|u|⌋₊ := Nat.le_floor (by norm_num; exact hu)
    have e : k + 10 = ⌊|u|⌋₊ := Nat.sub_add_cancel hn
    have e' : (k:ℝ) + 10 = ⌊|u|⌋₊ := by exact_mod_cast e
    rw [e']
    exact Nat.floor_le (abs_nonneg _)
  have hk' : (0:ℝ) ≤ k := by positivity
  calc
    _ ≤ 1 / (4 * (((k:ℝ)+9)*(k+10))) := by
      apply one_div_le_one_div_of_le (by positivity)
      rw [sq]
      gcongr
      linarith
    _ = wt k := by
      unfold wt cut
      push_cast
      field_simp
      ring

theorem tail_bound {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ M/4)
    {S : Finset ℕ} (hS : ∀ k ∈ S, k < M ∧ 10 ≤ |wrap M x k|) :
    (∑ k ∈ S, 1 / (4 * |wrap M x k| ^ 2)) ≤ 1/18 := by
  let T := (univ : Finset Bool) ×ˢ range (M+1)
  let f := fun p : Bool × ℕ => wt p.2
  have sub : S.image (shell M x) ⊆ T := by
    intro p hp
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hp
    obtain ⟨h,_⟩ := hS k hk
    have hm := residual hx hu h
    have hb : ⌊|wrap M x k|⌋₊ ≤ M := by
      have ha : (⌊|wrap M x k|⌋₊:ℝ) ≤ M := by
        have : (0:ℝ) ≤ M := by positivity
        linarith [Nat.floor_le (abs_nonneg (wrap M x k))]
      exact_mod_cast ha
    simp only [T,mem_product,mem_univ,true_and,mem_range,shell]
    omega
  calc
    _ ≤ ∑ k ∈ S, f (shell M x k) := sum_le_sum fun i hi => shell_weight _ (hS i hi).2
    _ = ∑ t ∈ S.image (shell M x), f t := (sum_image (shell_inj x hS)).symm
    _ ≤ ∑ t ∈ T, f t := sum_le_sum_of_subset_of_nonneg sub fun p _ _ => wt_nonneg p.2
    _ ≤ 1/18 := by
      unfold T f wt
      rw [sum_product]
      simp only [sum_range_sub',sum_const,card_univ,Fintype.card_bool,nsmul_eq_mul]
      have h : 0 ≤ cut (M+1) := by unfold cut; positivity
      have h₀ : cut 0 = 1/36 := by norm_num [cut]
      norm_num
      linarith


def rot (M : ℕ) (x : ℝ) : ℂ := ph (2 * (π*x/M))
def phi (M : ℕ) (x : ℝ) (j : ℕ) : ℂ := (rot M x)^j / (√(M:ℝ) : ℂ)
def coeff (M : ℕ) (k j : ℕ) : ℂ := ((rot M 1)^j)⁻¹ ^ k / (√(M:ℝ) : ℂ)
def fft (M : ℕ) (v : ℕ → ℂ) (k : ℕ) := ∑ j ∈ range M, coeff M k j * v j

theorem basic (hm : 0 < M) : IsPrimitiveRoot (rot M 1) M := by
  unfold rot ph
  convert Complex.isPrimitiveRoot_exp M hm.ne' using 2
  push_cast
  ring

theorem inverse (M k j : ℕ) :
    conj (coeff M k j) = ((rot M 1)^j) ^ k / (√(M:ℝ):ℂ) := by
  have a : conj ((rot M 1)⁻¹) = rot M 1 := by
    have h : ‖rot M 1‖ = 1 := ph_norm _
    rw [map_inv₀, inv_eq_of_mul_eq_one_right]
    rw [Complex.conj_mul',h]
    norm_num
  rw [coeff, map_div₀, Complex.conj_ofReal, ← inv_pow, map_pow, map_pow, a]

theorem unitary (hm : 0 < M) (j l : ℕ) (hj : j < M) (hl : l < M) :
    ∑ k ∈ range M, conj (coeff M k j) * coeff M k l =
      if j = l then (1 : ℂ) else 0 := by
  have d : (√(M:ℝ):ℂ) * (√(M:ℝ):ℂ) = M := by
    rw [← Complex.ofReal_mul,Real.mul_self_sqrt (by positivity)]
    simp
  have e (k : ℕ) : conj (coeff M k j) * coeff M k l =
        (rot M 1 ^ j / rot M 1 ^ l)^k / M := by
    rw [inverse,coeff,div_mul_div_comm,d,← mul_pow,div_eq_mul_inv (rot M 1^j)]
  simp_rw [e]
  rw [← sum_div, Grid.orth (basic hm) hm hj hl]
  split
  · exact div_self (Nat.cast_ne_zero.mpr hm.ne')
  · simp

theorem inner_pres (hm : 0 < M) (v w : ℕ → ℂ) :
    ∑ k ∈ range M, conj (fft M v k) * fft M w k = ∑ j ∈ range M, conj (v j) * w j := by
  have expn (k : ℕ) :
      conj (fft M v k) * fft M w k =
        ∑ j ∈ range M, ∑ l ∈ range M,
         (conj (coeff M k j) * coeff M k l) * (conj (v j) * w l) := by
    rw [fft,fft,map_sum,sum_mul]
    refine sum_congr rfl fun j _ => ?_
    rw [map_mul,mul_sum]
    refine sum_congr rfl fun l _ => ?_
    ring
  simp_rw [expn]
  rw [sum_comm]
  refine sum_congr rfl fun j hj => ?_
  rw [sum_comm]
  have e (l : ℕ) (hl : l ∈ range M) :
      (∑ k ∈ range M, conj (coeff M k j) * coeff M k l * (conj (v j) * w l)) =
      (if j = l then conj (v j) * w l else 0) := by
    rw [← sum_mul,unitary hm j l (mem_range.mp hj) (mem_range.mp hl)]
    split <;> simp
  rw [sum_congr rfl e, sum_ite_eq_of_mem _ j _ hj]

theorem parseval (hm : 0 < M) (v : ℕ → ℂ) :
    (∑ k ∈ range M, ‖fft M v k‖ ^ 2) = ∑ j ∈ range M, ‖v j‖ ^ 2 := by
  have h := inner_pres hm v v
  simp only [Complex.conj_mul'] at h
  exact_mod_cast h

theorem rot_norm (M : ℕ) (x : ℝ) : ‖rot M x‖ = 1 := ph_norm _

theorem norm_phi (hm : 0 < M) (x : ℝ) : (∑ j ∈ range M, ‖phi M x j‖ ^ 2) = 1 := by
  simp only [phi, norm_div, norm_pow, rot_norm, one_pow, Complex.norm_real,
    Real.norm_eq_abs, sq_abs, div_pow, Real.sq_sqrt (show (0:ℝ) ≤ M from by positivity),
    sum_const, card_range, nsmul_eq_mul]
  field_simp

theorem translate (hm : 0 < M) (x : ℝ) (k : ℕ) :
    rot M (wrap M x k) = (rot M 1 ^ k)⁻¹ * rot M x := by
  have hp : (0:ℝ) < M := by exact_mod_cast hm
  have period (y : ℝ) : rot M (y + M) = rot M y := by
    unfold rot
    rw [show 2 * (π * (y + M) / M) = 2 * (π*y/M) + 2*π by field_simp, ph_period]
  have e : rot M (wrap M x k) = rot M (x - k) := by
    unfold wrap
    split
    · exact period _
    · rfl
  rw [e, rot, rot, rot, ph,ph,ph,← Complex.exp_nat_mul, ← Complex.exp_neg, ← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem output (hm : 0 < M) (x : ℝ) (k : ℕ) :
    fft M (phi M x) k = amplitude M (wrap M x k) := by
  change _ = (∑ j ∈ range M, rot M (wrap M x k) ^ j) / M
  rw [fft,sum_div,translate hm]
  refine sum_congr rfl fun j _ => ?_
  have d : (√(M:ℝ):ℂ) * (√(M:ℝ):ℂ) = M := by
    rw [← Complex.ofReal_mul,Real.mul_self_sqrt (by positivity)]
    simp
  rw [coeff,phi,div_mul_div_comm,d,mul_pow,inv_pow,inv_pow,pow_right_comm (rot M 1) j k]

theorem fft_sub (M : ℕ) (v w : ℕ → ℂ) (k : ℕ) :
    fft M (fun j => v j - w j) k = fft M v k - fft M w k := by
  simp only [fft,mul_sub,sum_sub_distrib]

/-- Every event of a unit vector changes by at most 0.12 in this direction.
Interchanging the vectors gives the opposite inequality. -/
theorem stability (M : ℕ) (u v : ℕ → ℂ) (S : Finset ℕ) (hs : S ⊆ range M)
    (hu : ∑ j ∈ range M, ‖u j‖^2 = 1)
    (hd : ∑ j ∈ range M, ‖u j - v j‖^2 ≤ (6/100:ℝ)^2) :
    ∑ j ∈ S, ‖u j‖^2 ≤ (∑ j ∈ S, ‖v j‖^2) + 12/100 := by
  have sub : ∑ j ∈ S, ‖u j - v j‖^2 ≤ ∑ j ∈ range M, ‖u j - v j‖^2 :=
    sum_le_sum_of_subset_of_nonneg hs fun i _ _ => sq_nonneg _
  have u₁ : ∑ j ∈ S, ‖u j‖^2 ≤ ∑ j ∈ range M, ‖u j‖^2 :=
    sum_le_sum_of_subset_of_nonneg hs fun i _ _ => sq_nonneg _
  have pt (j : ℕ) : ‖u j‖^2 ≤ ‖v j‖^2 + (50/3)*‖u j - v j‖^2 +
      (3/100)*(‖u j‖^2 + ‖v j‖^2) := by
    have h := pow_le_pow_left₀ (abs_nonneg _) (abs_norm_sub_norm_le (u j) (v j)) 2
    rw [sq_abs] at h
    linarith [sq_nonneg (100 * (‖u j‖ - ‖v j‖) - 3 * (‖u j‖ + ‖v j‖)),
      sq_nonneg (‖u j‖ - ‖v j‖)]
  have h := sum_le_sum (s:=S) (fun j _ => pt j)
  simp only [sum_add_distrib,← mul_sum] at h
  linarith only [h,hu,u₁,hd,sub]

def estimate (M : ℕ) (A : ℝ) (k : ℕ) := A * decode M k / M

theorem good_reading (hm : 0 < M) {A S η : ℝ} (ha : 0 < A) (hs : 0 ≤ S)
    (hs' : S ≤ A/4) (budget : 40*A ≤ η*M)
    {k : ℕ} (hk : k < M) (hb : |wrap M (M*S/A) k| < 10) :
    |estimate M A k - S| ≤ η := by
  have hm' : (0:ℝ) < M := by exact_mod_cast hm
  have hx : 0 ≤ (M:ℝ)*S/A := by positivity
  have hu : (M:ℝ)*S/A ≤ M/4 := by
    rw [div_le_iff₀ ha]
    nlinarith
  have h₁ := (projection hx hu hk).trans hb.le
  unfold estimate
  rw [show A * decode M k / M - S = A * (decode M k - M*S/A) / M by field_simp,
    abs_div,abs_mul,abs_of_pos ha,abs_of_pos hm',div_le_iff₀ hm']
  nlinarith

theorem ideal_bad (hm : 0 < M) {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ M/4)
    (bad : Finset ℕ) (hb : ∀ k ∈ bad, k < M ∧ 10 ≤ |wrap M x k|) :
    (∑ k ∈ bad, ‖fft M (phi M x) k‖ ^ 2) ≤ 1/18 := by
  apply le_trans _ (tail_bound hx hu hb)
  refine sum_le_sum fun k hk => ?_
  rw [output hm]
  exact amplitude_bound hm (residual hx hu (hb k hk).1)
    (lt_of_lt_of_le (by norm_num) (hb k hk).2)

/-- Any unit input within 0.06 of the phase state recovers S to η with probability ≥ 2/3. -/
theorem success (hm : 0 < M) {A S η : ℝ} (ha : 0 < A) (hs : 0 ≤ S)
    (hs' : S ≤ A/4) (budget : 40*A ≤ η*M) (u : ℕ → ℂ)
    (hn : (∑ j ∈ range M, ‖u j‖^2) = 1)
    (hd : (∑ j ∈ range M, ‖u j - phi M (M*S/A) j‖^2) ≤ (6/100:ℝ)^2) :
    (2:ℝ)/3 ≤ ∑ k ∈ (range M).filter (fun k => |estimate M A k - S| ≤ η),
      ‖fft M u k‖ ^ 2 := by
  let P := fun k => |estimate M A k - S| ≤ η
  let bad := (range M).filter (fun k => ¬ P k)
  let x := (M:ℝ)*S/A
  have hx : 0 ≤ x := by unfold x; positivity
  have hu : x ≤ M/4 := by
    unfold x
    rw [div_le_iff₀ ha]
    nlinarith [show (0:ℝ) ≤ M from by positivity]
  have q : ∀ k ∈ bad, k < M ∧ 10 ≤ |wrap M x k| := by
    intro k hk
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hk
    exact ⟨mem_range.mp h₁, le_of_not_gt (fun h => h₂
      (good_reading hm ha hs hs' budget (mem_range.mp h₁) h))⟩
  have q₁ := ideal_bad hm hx hu bad q
  have q₂ : (∑ k ∈ range M, ‖fft M u k - fft M (phi M x) k‖^2) ≤ (6/100:ℝ)^2 := by
    simp_rw [← fft_sub]
    rw [parseval hm]
    exact hd
  have hn₁ := (parseval hm u).trans hn
  have q₃ := stability M _ _ bad (filter_subset _ _) hn₁ q₂
  have q₄ : (∑ k ∈ (range M).filter P, ‖fft M u k‖ ^ 2) +
            (∑ k ∈ bad, ‖fft M u k‖ ^ 2) = 1 := by
    unfold bad
    rw [sum_filter_add_sum_filter_not, parseval hm, hn]
  change (2:ℝ)/3 ≤ ∑ k ∈ (range M).filter P, ‖fft M u k‖ ^ 2
  linarith only [q₁,q₃,q₄]


/-- The manuscript's choice of a multiple of four needs only a constant overhead. -/
theorem allocate {A η : ℝ} (ha : 0 < A) (he : 0 < η) (he' : η ≤ A) :
    ∃ M : ℕ, 0 < M ∧ 4 ∣ M ∧ 40*A ≤ η*M ∧ 2*π*M/A ≤ 88*π/η := by
  let k := ⌈10*A/η⌉₊
  have h₁ : 10*A/η ≤ (k:ℝ) := Nat.le_ceil _
  have h₂ : (k:ℝ) < 10*A/η + 1 := Nat.ceil_lt_add_one (by positivity)
  have hp : (0:ℝ) < k := lt_of_lt_of_le (by positivity) h₁
  have hn : 0 < k := by exact_mod_cast hp
  refine ⟨4*k, by positivity, dvd_mul_right _ _, ?_, ?_⟩
  · push_cast
    rw [div_le_iff₀ he] at h₁
    linarith
  · push_cast
    have hh : (k:ℝ)*η ≤ 11*A := by
      have h : (k:ℝ)-1 < 10*A/η := by linarith
      rw [lt_div_iff₀ he] at h
      linarith
    rw [div_le_div_iff₀ ha he]
    linarith [mul_le_mul_of_nonneg_left hh (Real.pi_pos.le)]


/-- A common register size works for every S in [0, log N] in nats. -/
theorem bits {N ε : ℝ} (hn : 2 ≤ N) (he : 0 < ε) (he' : ε ≤ 1/32) :
    ∃ M : ℕ, 0 < M ∧ 4 ∣ M ∧ 2*π*M/(4*log N) ≤ 88*π/(ε*log 2) ∧
      ∀ S : ℝ, 0 ≤ S → S ≤ log N → ∀ u : ℕ → ℂ,
        (∑ j ∈ range M, ‖u j‖^2) = 1 →
        (∑ j ∈ range M, ‖u j - phi M (M*S/(4*log N)) j‖^2) ≤ (6/100:ℝ)^2 →
        (2:ℝ)/3 ≤ ∑ k ∈ (range M).filter
          (fun k => |estimate M (4*log N) k / log 2 - S / log 2| ≤ ε),
          ‖fft M u k‖ ^ 2 := by
  have h₂ : 0 < log 2 := log_pos (by norm_num)
  have h₃ := log_le_log (show (0:ℝ) < 2 by norm_num) hn
  have ha : 0 < 4*log N := by linarith
  have he₁ : ε*log 2 ≤ 4*log N := by nlinarith
  obtain ⟨M,hm,d,b,t⟩ := allocate ha (mul_pos he h₂) he₁
  refine ⟨M,hm,d,t,?_⟩
  intro S hs hs' u hu h
  simp_rw [← sub_div,abs_div,abs_of_pos h₂,div_le_iff₀ h₂]
  exact success hm ha hs (by linarith) b u hu h

end Abilitesophi.Dial
