import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Real amplitudes for the marked-row experiment. A turn applies one sign
oracle followed by reflection in the known flat starting vector. -/
noncomputable section
namespace Abilitesophi.Marked
open Real Finset
variable {Ω : Type} [Fintype Ω]

def state (marked : Ω → Bool) (a b t : ℝ) (i : Ω) :=
  if marked i then sin t / a else cos t / b

def turn (marked : Ω → Bool) (v x : Ω → ℝ) (i : Ω) :=
  2 * (∑ j, v j * (if marked j then -x j else x j)) * v i -
      (if marked i then -x i else x i)

def run (marked : Ω → Bool) (v : Ω → ℝ) : ℕ → Ω → ℝ
  | 0 => v
  | q+1 => turn marked v (run marked v q)

variable (f : Ω → Bool) {a b θ : ℝ}
def count (f : Ω → Bool) (y : Bool) := ((univ : Finset Ω).filter (fun i => f i = y)).card

theorem split (r s : ℝ) :
    (∑ i, if f i then r else s) = count f true * r + count f false * s := by
  rw [← sum_filter_add_sum_filter_not univ (fun i => f i = true)]
  have h (v : Bool) : (∑ i ∈ univ.filter (fun i => f i = v), if f i then r else s) =
      (count f v:ℝ)*(if v then r else s) := by
    calc
      _ = ∑ _i ∈ univ.filter (fun i => f i = v), if v then r else s := by
        apply sum_congr rfl
        intro i hi
        rw [(mem_filter.mp hi).2]
      _ = _ := by simp [count]
  simp only [Bool.not_eq_true]
  rw [h,h]
  simp

theorem angle (θ t : ℝ) (ha : 0 < a) (hb : 0 < b)
    (ma : (count f true:ℝ) = a^2) (mb : (count f false:ℝ) = b^2) :
    turn f (state f a b θ) (state f a b t) = state f a b (2*θ+t) := by
  have h : (∑ j, state f a b θ j *
      (if f j then -state f a b t j else state f a b t j)) = cos (θ+t) := by
    have e (j : Ω) : state f a b θ j * (if f j then -state f a b t j else state f a b t j) =
        if f j then sin θ/a * (-(sin t/a)) else cos θ/b * (cos t/b) := by
      cases hj : f j <;> simp [state,hj]
    simp_rw [e]
    rw [split,ma,mb,cos_add]
    field_simp
    ring
  have s : sin (2*θ+t) = 2*cos (θ+t)*sin θ + sin t := by
    have z := sin_sub (θ+t) θ
    rw [add_sub_cancel_left] at z
    rw [show 2*θ+t = (θ+t)+θ by ring,sin_add]
    linarith
  have c : cos (2*θ+t) = 2*cos (θ+t)*cos θ - cos t := by
    have z := cos_sub (θ+t) θ
    rw [add_sub_cancel_left] at z
    rw [show 2*θ+t = (θ+t)+θ by ring,cos_add]
    linarith
  funext i
  rw [turn,h]
  cases hi : f i <;> simp [state,hi,s,c] <;> ring

theorem amplify (θ : ℝ) (ha : 0 < a) (hb : 0 < b)
    (ma : (count f true:ℝ) = a^2) (mb : (count f false:ℝ) = b^2) (q : ℕ) :
    run f (state f a b θ) q = state f a b ((2*q+1)*θ) := by
  induction q with
  | zero => simp [run]
  | succ q ih =>
    rw [run,ih,angle f θ _ ha hb ma mb]
    push_cast
    ring_nf

theorem rounds (θ : ℝ) (ht : 0 < θ) (hu : θ ≤ π/4) :
    ∃ q : ℕ, q = ⌊π/(4*θ)⌋₊ ∧ (q:ℝ) * sin θ ≤ π/4 ∧ 1/2 ≤ sin ((2*q+1)*θ)^2 := by
  let q := ⌊π/(4*θ)⌋₊
  have h : (q:ℝ) ≤ π/(4*θ) := Nat.floor_le (by positivity)
  have g : π/(4*θ) < (q:ℝ)+1 := Nat.lt_floor_add_one _
  rw [le_div_iff₀ (by positivity)] at h
  rw [div_lt_iff₀ (by positivity)] at g
  refine ⟨q,rfl,(mul_le_mul_of_nonneg_left (sin_le ht.le) (Nat.cast_nonneg q)).trans
    (by linarith),?_⟩
  let t := (2*(q:ℝ)+1)*θ
  have l : π/4 ≤ t := by unfold t; linarith
  have r : t ≤ 3*π/4 := by unfold t; linarith
  have x : sin (π/4) ≤ sin t := by
    by_cases a : t ≤ π/2
    · exact sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) a l
    · rw [← sin_pi_sub t]
      exact sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) (by linarith) (by linarith)
  rw [sin_pi_div_four] at x
  have z := pow_le_pow_left₀ (by positivity) x 2
  rw [div_pow,Real.sq_sqrt (by norm_num)] at z
  exact (by norm_num : (1:ℝ)/2 ≤ 2/2^2).trans z

theorem distribution {t : ℝ} (ha : 0 < a) (ma : (count f true:ℝ) = a^2)
    (s : Finset Ω) (h : ∀ i ∈ s, f i = true) :
    ∑ i ∈ s, (state f a b t i)^2 = sin t ^2 * (s.card / (count f true:ℝ)) := by
  calc
    _ = ∑ _i ∈ s, (sin t/a)^2 := by
      exact sum_congr rfl fun i hi => by simp [state,h i hi]
    _ = _ := by
      rw [ma,sum_const,nsmul_eq_mul]
      field_simp

end Abilitesophi.Marked
