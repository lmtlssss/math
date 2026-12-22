import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
Heavy-atom lower bound. The two query circuits differ only in the angle
of their active rotations. The predicates below expose the required reduction
from a quantum oracle circuit to coordinate pairs, including inverse calls.
The output is a standard basis measurement on a finite complex Hilbert space.
-/

open Real Set
noncomputable section
namespace Abilitesophi.Heavy

/-- Entropy in nats for a distinguished mass 1-t and N-1 equal remaining masses. -/
def S (N t : ℝ) := -(1-t)*log (1-t) - t*log t + t*log (N-1)

theorem mass_formula {N t : ℝ} (hn : 2 ≤ N) (ht : 0 < t) :
    -(1-t)*log (1-t) - (N-1)*(t/(N-1))*log (t/(N-1)) = S N t := by
  have h : 0 < N-1 := by linarith
  rw [Real.log_div ht.ne' h.ne', mul_div_cancel₀ _ h.ne']
  unfold S
  ring

theorem kl_piece {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    a * (log a - log b) ≥ a - b := by
  have h := log_le_sub_one_of_pos (div_pos hb ha)
  rw [Real.log_div hb.ne' ha.ne'] at h
  have h' := mul_le_mul_of_nonneg_left h ha.le
  rw [mul_sub a (b/a) 1, mul_div_cancel₀ _ ha.ne'] at h'
  linarith

theorem tangent {N t s : ℝ} (ht : 0 < t) (ht' : t < 1)
    (hs : 0 < s) (hs' : s < 1) :
    (s-t) * (log (1-s) - log s + log (N-1)) ≤ S N s - S N t := by
  unfold S
  linarith [kl_piece ht hs, kl_piece (sub_pos.mpr ht') (sub_pos.mpr hs')]

theorem slope_bound {N s : ℝ} (hn : 2 ≤ N) (hs : 0 < s) (h : s ≤ 13/32) :
    log N / 2 ≤ log (1-s) - log s + log (N-1) := by
  have hs' : 0 < 1-s := by linarith
  have hm : 0 < N-1 := by linarith
  have hn' : 0 < N := by linarith
  have hr : (19:ℝ)/13 ≤ (1-s)/s := (le_div_iff₀ hs).mpr (by linarith)
  have hp : N ≤ (19/13*(N-1))^2 := by
    nlinarith [mul_nonneg (show 0 ≤ N-2 by linarith) (show 0 ≤ N-1/2 by linarith)]
  have hq := log_le_log hn' (hp.trans (pow_le_pow_left₀
    (by positivity) (mul_le_mul_of_nonneg_right hr hm.le) 2))
  rw [Real.log_pow, Real.log_mul (div_pos hs' hs).ne' hm.ne',
    Real.log_div hs'.ne' hs.ne'] at hq
  norm_num at hq
  linarith

def offset (N η : ℝ) := 5 * η / log N

theorem offset_spec {N η : ℝ} (hn : 2 ≤ N) (hη : 0 < η) (h : η ≤ log 2 / 32) :
    0 < offset N η ∧ 1/4 + offset N η ≤ 13/32 ∧
    offset N η * log N = 5 * η := by
  have hl := log_pos (show 1 < N by linarith)
  have h₂ := log_le_log (by norm_num : (0:ℝ) < 2) hn
  unfold offset
  refine ⟨by positivity, ?_, div_mul_cancel₀ _ hl.ne'⟩
  have sm : 5 * η / log N ≤ 5/32 := (div_le_iff₀ hl).mpr (by linarith)
  linarith

theorem separation {N η : ℝ} (hn : 2 ≤ N) (hη : 0 < η) (h : η ≤ log 2 / 32) :
    S N (1/4) + 2*η < S N (1/4 + offset N η) := by
  obtain ⟨hp, hu, he⟩ := offset_spec hn hη h
  have hl := slope_bound hn (by linarith : 0 < 1/4 + offset N η) hu
  have ht := tangent (N := N) (by norm_num : (0:ℝ) < 1/4)
    (by norm_num) (by linarith : 0 < 1/4 + offset N η) (by linarith)
  linarith [mul_le_mul_of_nonneg_left hl hp.le]

theorem root_increment {a b : ℝ} (ha : 1/4 ≤ a) (hab : a ≤ b) :
    0 ≤ √b - √a ∧ √b - √a ≤ b - a := by
  have h := sqrt_le_sqrt hab
  have hlo : 1/2 ≤ √a := by
    have h' := sqrt_le_sqrt (show ((1:ℝ)/2)^2 ≤ a by linarith)
    rwa [sqrt_sq (by norm_num : (0:ℝ) ≤ 1/2)] at h'
  refine ⟨sub_nonneg.mpr h, ?_⟩
  nlinarith [sq_sqrt (show 0 ≤ a by linarith), sq_sqrt (show 0 ≤ b by linarith),
    mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ √b + √a - 1 by linarith)]

/-- Squared chord between the two query rotations. -/
def chordSq (t s : ℝ) := (√(1-s) - √(1-t))^2 + (√s - √t)^2

theorem chord_bound {t s : ℝ} (ht : 1/4 ≤ t) (h : t ≤ s) (hs : s ≤ 3/4) :
    chordSq t s ≤ 2 * (s-t)^2 := by
  obtain ⟨hp, hu⟩ := root_increment ht h
  obtain ⟨h'p, h'u⟩ := root_increment (show 1/4 ≤ 1-s by linarith)
    (show 1-s ≤ 1-t by linarith)
  unfold chordSq
  have h'e : √(1-t) - √(1-s) ≤ s-t := by linarith
  linarith [pow_le_pow_left₀ hp hu 2, pow_le_pow_left₀ h'p h'e 2]

theorem plane_identity (t s x y : ℝ) :
    ((√(1-s)*x - √s*y) - (√(1-t)*x - √t*y))^2 +
    ((√s*x + √(1-s)*y) - (√t*x + √(1-t)*y))^2 =
    chordSq t s * (x^2 + y^2) := by
  unfold chordSq
  ring

/-- Include one plane for each real or imaginary ancillary coordinate.
For the inverse query use the vertically reflected basis in its plane.
Inactive coordinates contribute zero. -/
def movement (t s x y : ℝ) :=
    ((√(1-s)*x - √s*y) - (√(1-t)*x - √t*y))^2 +
    ((√s*x + √(1-s)*y) - (√t*x + √(1-t)*y))^2

theorem direct_sum_bound {ι : Type*} (I : Finset ι) (t s : ℝ) (x y : ι → ℝ)
    (h : ∑ i ∈ I, (x i ^ 2 + y i ^ 2) ≤ 1) :
    ∑ i ∈ I, movement t s (x i) (y i) ≤ chordSq t s := by
  have e (i : ι) : movement t s (x i) (y i) =
      chordSq t s * (x i ^ 2 + y i ^ 2) := plane_identity _ _ _ _
  simp_rw [e, ← Finset.mul_sum]
  exact mul_le_of_le_one_right (by unfold chordSq; positivity) h

variable {V : Type*} [NormedAddCommGroup V]

/-- A layer whose active part splits into two-dimensional rotations. -/
def rotates (t s : ℝ) (u v : V) :=
  ∃ (d : ℕ) (x y : Fin d → ℝ),
    (∑ i, (x i ^ 2 + y i ^ 2) ≤ 1) ∧
    ‖u-v‖^2 = ∑ i, movement t s (x i) (y i)

theorem rotates_bound {t s : ℝ} {u v : V} (h : rotates t s u v) :
    ‖u-v‖^2 ≤ chordSq t s := by
  obtain ⟨d, x, y, unit, eq⟩ := h
  rw [eq]
  exact direct_sum_bound _ _ _ x y unit

/-- Two query circuits use a common input, with the same gates between calls. -/
def run (x : V) (f : ℕ → V → V) : ℕ → V
  | 0 => x
  | n+1 => f n (run x f n)

theorem hybrid {x : V} (hx : ‖x‖ ≤ 1)
    {f g : ℕ → V → V} (hf : ∀ n u v, ‖f n u - f n v‖ ≤ ‖u-v‖)
    (hg : ∀ n u, ‖u‖ ≤ 1 → ‖g n u‖ ≤ 1)
    {δ : ℝ} (hd : ∀ n u, ‖u‖ ≤ 1 → ‖f n u - g n u‖ ≤ δ)
    (q : ℕ) : ‖run x f q - run x g q‖ ≤ q * δ ∧ ‖run x g q‖ ≤ 1 := by
  induction q with
  | zero => simp [run, hx]
  | succ n ih =>
    refine ⟨?_, hg _ _ ih.2⟩
    rw [run, run, Nat.cast_succ, add_mul, one_mul]
    refine le_trans ?_ (add_le_add (le_trans (hf n _ _) ih.1) (hd n _ ih.2))
    rw [← sub_add_sub_cancel (f n (run x f n)) (f n (run x g n)) (g n (run x g n))]
    exact norm_add_le _ _

/-- A single acceptance effect acts on the two final states. -/
theorem detector {x y : V} {p : V → ℝ} (hy : ‖y‖ ≤ 1)
    (hp : ∀ u v, |p u - p v| ≤ ‖u-v‖) (p0 : p 0 = 0)
    (hlo : p x ^ 2 ≤ 1/3) (hhi : 2/3 ≤ p y ^ 2) :
    1/6 ≤ ‖x-y‖ := by
  have hl := hp y 0
  rw [p0, sub_zero, sub_zero] at hl
  obtain ⟨hl₁, hl₂⟩ := abs_le.mp (hl.trans hy)
  have hx₁ : -1 ≤ p x := by nlinarith [sq_nonneg (p x + 1)]
  have hx₂ : p x ≤ 1 := by nlinarith [sq_nonneg (p x - 1)]
  have bound : p y ^ 2 - p x ^ 2 ≤ ‖x-y‖ * 2 := by
    calc
      _ = (p y - p x) * (p y + p x) := by ring
      _ ≤ |(p y - p x) * (p y + p x)| := le_abs_self _
      _ ≤ ‖x-y‖ * 2 := by
        rw [abs_mul, abs_sub_comm]
        exact mul_le_mul (hp x y) (abs_le.mpr ⟨by linarith, by linarith⟩)
          (abs_nonneg _) (norm_nonneg _)
  linarith

/-- An estimator supplies an acceptance amplitude for any event in the output space.
Its squared value gives the probability of that event. -/
structure Readout (V : Type*) [NormedAddCommGroup V] where
  amp : Set ℝ → V → ℝ
  lipschitz : ∀ A x y, |amp A x - amp A y| ≤ ‖x-y‖
  zero : ∀ A, amp A 0 = 0
  disjoint : ∀ A B, Disjoint A B → ∀ x, ‖x‖ ≤ 1 → amp A x ^ 2 + amp B x ^ 2 ≤ 1

section Born
variable {ι : Type*} [Fintype ι]

/-- A finite output register whose basis index determines the reported real number.
Ancillary indices can share the same output. -/
def restrictOutput (r : ι → ℝ) (A : Set ℝ) (x : EuclideanSpace ℂ ι) :
    EuclideanSpace ℂ ι := by
  classical
  exact WithLp.toLp 2 (fun i => if r i ∈ A then x i else 0)

theorem output_contraction (r : ι → ℝ) (A : Set ℝ) (x y : EuclideanSpace ℂ ι) :
    ‖restrictOutput r A x - restrictOutput r A y‖ ≤ ‖x-y‖ := by
  classical
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
    EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases h : r i ∈ A
  · simp [restrictOutput, h]
  · simp [restrictOutput, h]

theorem output_disjoint (r : ι → ℝ) {A B : Set ℝ} (h : Disjoint A B)
    (x : EuclideanSpace ℂ ι) :
    ‖restrictOutput r A x‖^2 + ‖restrictOutput r B x‖^2 ≤ ‖x‖^2 := by
  classical
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases ha : r i ∈ A
  · have hb : r i ∉ B := fun h' => Set.disjoint_left.mp h ha h'
    simp [restrictOutput, ha, hb]
  · by_cases hb : r i ∈ B
    · simp [restrictOutput, ha, hb]
    · simp [restrictOutput, ha, hb]

def born (r : ι → ℝ) : Readout (EuclideanSpace ℂ ι) where
  amp A x := ‖restrictOutput r A x‖
  lipschitz A x y := (abs_norm_sub_norm_le _ _).trans (output_contraction r A x y)
  zero A := by
    have z : restrictOutput r A 0 = 0 := by
      ext i
      simp [restrictOutput]
    rw [z, norm_zero]
  disjoint _ _ h x hx := (output_disjoint r h x).trans
    (by simpa using pow_le_pow_left₀ (norm_nonneg x) hx 2)

end Born

def accurate (p : Readout V) (v : V) (s η : ℝ) :=
  2/3 ≤ p.amp (Icc (s-η) (s+η)) v ^ 2

theorem heavy_lower {N η : ℝ} (hn : 2 ≤ N) (hη : 0 < η) (h : η ≤ log 2 / 32)
    {x : V} (hx : ‖x‖ ≤ 1)
    {f g : ℕ → V → V} (hf : ∀ n u v, ‖f n u - f n v‖ ≤ ‖u-v‖)
    (hf' : ∀ n u, ‖u‖ ≤ 1 → ‖f n u‖ ≤ 1)
    (hg : ∀ n u, ‖u‖ ≤ 1 → ‖g n u‖ ≤ 1)
    (hd : ∀ n u, ‖u‖ ≤ 1 →
      rotates (1/4) (1/4 + offset N η) (f n u) (g n u))
    (q : ℕ) (p : Readout V)
    (a : accurate p (run x f q) (S N (1/4)) η)
    (b : accurate p (run x g q) (S N (1/4 + offset N η)) η) :
    log N ≤ 60 * q * η := by
  obtain ⟨hp, hu, he⟩ := offset_spec hn hη h
  have hb := chord_bound (by norm_num : (1:ℝ)/4 ≤ 1/4)
    (show 1/4 ≤ 1/4 + offset N η by linarith) (by linarith)
  have diff : ∀ n u, ‖u‖ ≤ 1 → ‖f n u - g n u‖ ≤ 2 * offset N η := by
    intro n u hu'
    by_contra! hbad
    have hh := pow_lt_pow_left₀ hbad (by positivity) (by decide : (2:ℕ) ≠ 0)
    nlinarith [(rotates_bound (hd n u hu')).trans hb]
  obtain ⟨d, yg⟩ := hybrid hx hf hg diff q
  have xf : ‖run x f q‖ ≤ 1 := by
    clear d yg a b
    induction q with
    | zero => exact hx
    | succ n ih => exact hf' _ _ ih
  let A := Icc (S N (1/4)-η) (S N (1/4)+η)
  let B := Icc (S N (1/4 + offset N η)-η) (S N (1/4 + offset N η)+η)
  have dis : Disjoint A B := by
    rw [Set.disjoint_left]
    intro z hz hz'
    linarith [hz.2, hz'.1, separation hn hη h]
  have hlo : p.amp B (run x f q) ^ 2 ≤ 1/3 := by
    change 2/3 ≤ p.amp A (run x f q) ^ 2 at a
    linarith [p.disjoint A B dis _ xf]
  have lo := detector yg (p.lipschitz B) (p.zero B) hlo b
  have hl := log_pos (show 1 < N by linarith)
  linarith [mul_le_mul_of_nonneg_right (lo.trans d) hl.le,
    congrArg (fun r : ℝ => (q:ℝ) * r) he]

/-- Measured in bits, the same argument gives log₂ N ≤ 60 q ε.
The register readout below is scaled to nats before testing accuracy. -/
theorem heavy_bits {ι : Type*} [Fintype ι] {N ε : ℝ} (hn : 2 ≤ N)
    (hε : 0 < ε) (h : ε ≤ 1/32)
    {x : EuclideanSpace ℂ ι} (hx : ‖x‖ ≤ 1)
    {f g : ℕ → EuclideanSpace ℂ ι → EuclideanSpace ℂ ι}
    (hf : ∀ n u v, ‖f n u - f n v‖ ≤ ‖u-v‖)
    (hf' : ∀ n u, ‖u‖ ≤ 1 → ‖f n u‖ ≤ 1)
    (hg : ∀ n u, ‖u‖ ≤ 1 → ‖g n u‖ ≤ 1)
    (hd : ∀ n u, ‖u‖ ≤ 1 →
      rotates (1/4) (1/4 + offset N (ε*log 2)) (f n u) (g n u))
    (q : ℕ) (r : ι → ℝ)
    (a : accurate (born r) (run x f q) (S N (1/4)) (ε*log 2))
    (b : accurate (born r) (run x g q) (S N (1/4 + offset N (ε*log 2))) (ε*log 2)) :
    log N / log 2 ≤ 60 * q * ε := by
  have hl := log_pos (by norm_num : (1:ℝ) < 2)
  rw [div_le_iff₀ hl]
  have hi : ε * log 2 ≤ log 2 / 32 := by
    linarith [mul_le_mul_of_nonneg_right h hl.le]
  have hnats := heavy_lower hn (mul_pos hε hl) hi hx hf hf' hg hd q (born r) a b
  linarith

end Abilitesophi.Heavy
