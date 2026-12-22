import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
Bounded perturbations of a product of query layers. The truncation keeps
terms containing fewer than k perturbations. The geometric bound uses
a weighted recurrence and makes no independence assumption on the layers.
-/

noncomputable section
namespace Abilitesophi.Dilution

variable {V : Type} [NormedAddCommGroup V]

structure Step (V : Type) where
  base : V → V
  diff : V → V

def Good (δ : ℝ) (a : Step V) : Prop :=
  (∀ x, ‖a.base x + a.diff x‖ ≤ ‖x‖) ∧
  (∀ x y, ‖a.base x - a.base y‖ ≤ ‖x-y‖) ∧
  (∀ x y, ‖a.diff x - a.diff y‖ ≤ δ * ‖x-y‖)

def run (x : V) : List (Step V) → V
  | [] => x
  | g :: gs => g.base (run x gs) + g.diff (run x gs)

def trunc (x : V) : List (Step V) → ℕ → V
  | _, 0 => 0
  | [], _+1 => x
  | g :: gs, k+1 => g.base (trunc x gs (k+1)) + g.diff (trunc x gs k)

theorem unit_run {δ : ℝ} {x : V} (hx : ‖x‖ ≤ 1)
    (gs : List (Step V)) (hg : ∀ g ∈ gs, Good δ g) : ‖run x gs‖ ≤ 1 := by
  induction gs with
  | nil => exact hx
  | cons g gs ih =>
    exact ((hg g (by simp)).1 _).trans (ih (by intro a h; exact hg a (by simp [h])))

theorem weighted_error {δ : ℝ} (hd : 0 ≤ δ) {x : V} (hx : ‖x‖ ≤ 1)
    (gs : List (Step V)) (hg : ∀ g ∈ gs, Good δ g) (k : ℕ) :
    8^k * ‖run x gs - trunc x gs k‖ ≤ (1 + 8*δ)^gs.length := by
  induction gs generalizing k with
  | nil =>
    cases k with
    | zero => simpa [run, trunc] using hx
    | succ k => simp [run, trunc]
  | cons g gs ih =>
    have ht : ∀ a ∈ gs, Good δ a := by intro a ha; exact hg a (by simp [ha])
    cases k with
    | zero =>
      rw [trunc, pow_zero, one_mul, sub_zero]
      exact (unit_run hx _ hg).trans (one_le_pow₀ (by linarith))
    | succ k =>
      have h := hg g (by simp)
      have haux : ‖run x (g::gs) - trunc x (g::gs) (k+1)‖ ≤
          ‖run x gs - trunc x gs (k+1)‖ + δ * ‖run x gs - trunc x gs k‖ := by
        rw [run, trunc, add_sub_add_comm]
        exact (norm_add_le _ _).trans (add_le_add (h.2.1 _ _) (h.2.2 _ _))
      rw [List.length_cons]
      calc
        _ ≤ 8^(k+1) * (‖run x gs - trunc x gs (k+1)‖ + δ * ‖run x gs - trunc x gs k‖) :=
          mul_le_mul_of_nonneg_left haux (by positivity)
        _ = 8^(k+1) * ‖run x gs - trunc x gs (k+1)‖ +
            8*δ * (8^k * ‖run x gs - trunc x gs k‖) := by ring
        _ ≤ (1+8*δ)^gs.length + 8*δ * (1+8*δ)^gs.length :=
          add_le_add (ih ht (k+1)) (mul_le_mul_of_nonneg_left (ih ht k) (by positivity))
        _ = (1+8*δ)^(gs.length+1) := by ring

theorem growth (t k : ℕ) {δ : ℝ} (hd : 0 ≤ δ)
    (budget : 8 * (t : ℝ) * δ ≤ k) :
    (1 + 8*δ)^t ≤ (4:ℝ)^k := by
  calc
    (1 + 8*δ)^t ≤ (Real.exp (8*δ))^t :=
      pow_le_pow_left₀ (by positivity) (by rw [add_comm]; exact Real.add_one_le_exp _) _
    _ = Real.exp ((t : ℝ) * (8*δ)) := (Real.exp_nat_mul _ _).symm
    _ ≤ Real.exp ((k : ℝ) * 1) := Real.exp_le_exp.mpr (by linarith)
    _ = (Real.exp 1)^k := Real.exp_nat_mul _ _
    _ ≤ (4:ℝ)^k := pow_le_pow_left₀ (Real.exp_pos _).le
      (by linarith [Real.exp_one_lt_three]) _

theorem tail {δ : ℝ} (hd : 0 ≤ δ) {x : V} (hx : ‖x‖ ≤ 1)
    (gs : List (Step V)) (hg : ∀ g ∈ gs, Good δ g) (k : ℕ)
    (budget : 8 * (gs.length : ℝ) * δ ≤ k) :
    ‖run x gs - trunc x gs k‖ ≤ (1/2 : ℝ)^k := by
  apply le_of_mul_le_mul_left _ (show 0 < (8:ℝ)^k by positivity)
  rw [← mul_pow, show (8:ℝ)*(1/2)=4 by norm_num]
  exact (weighted_error hd hx gs hg k).trans (growth _ _ hd budget)

def Detector (f : V → ℝ) : Prop :=
  (∀ x, 0 ≤ f x) ∧ (∀ x, f x ≤ ‖x‖) ∧ (∀ x y, |f x - f y| ≤ ‖x-y‖)

theorem probability_bias {f : V → ℝ} (hf : Detector f) {x y : V}
    (hx : ‖x‖ ≤ 1) (d : ‖x-y‖ ≤ (1:ℝ)/32) :
    |f x ^ 2 - f y ^ 2| ≤ (65:ℝ)/1024 := by
  have p := (hf.2.2 _ _).trans d
  have h1 := (hf.2.1 x).trans hx
  have h2 : f y ≤ 33/32 := by linarith [(abs_le.mp p).1]
  rw [sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg (hf.1 x) (hf.1 y))]
  have h3 : f x + f y ≤ 65/32 := by linarith
  calc
    _ ≤ ((65:ℝ)/32)*(1/32) := mul_le_mul h3 p (abs_nonneg _) (by norm_num)
    _ = _ := by norm_num

theorem truncated_detector {δ : ℝ} (hd : 0 ≤ δ) {x : V} (hx : ‖x‖ ≤ 1)
    {f : V → ℝ} (hf : Detector f)
    (gs : List (Step V)) (hg : ∀ g ∈ gs, Good δ g) (k : ℕ)
    (hk : 5 ≤ k) (budget : 8 * (gs.length : ℝ) * δ ≤ k) :
    |f (run x gs) ^ 2 - f (trunc x gs k) ^ 2| ≤ (65:ℝ)/1024 := by
  apply probability_bias hf (unit_run hx _ hg)
  refine (tail hd hx gs hg k budget).trans ?_
  have h : (1/2:ℝ)^k ≤ (1/2:ℝ)^5 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
  exact h.trans (by norm_num)

/-- Every probability average contracts uniform errors. -/
def Stable {X : Type} (E : (X → ℝ) → ℝ) : Prop :=
  ∀ (f g : X → ℝ) (b : ℝ), (∀ i, |f i - g i| ≤ b) → |E f - E g| ≤ b

/-- A gap of 1/4 suffices. The matched expectation is the equality of
the truncated quadratic observations under the two preparations. -/
theorem query_bound {X : Type} {δ : ℝ} (hd : 0 ≤ δ)
    {x : V} (hx : ‖x‖ ≤ 1) {f : V → ℝ} (hf : Detector f)
    (g : X → List (Step V)) (hg : ∀ i, ∀ a ∈ g i, Good δ a)
    (q k : ℕ) (hk : 5 ≤ k) (ht : ∀ i, (g i).length = q)
    {E F : (X → ℝ) → ℝ} (he : Stable E) (hf' : Stable F)
    (matched : E (fun i => f (trunc x (g i) k) ^ 2) =
               F (fun i => f (trunc x (g i) k) ^ 2))
    (gap : (1:ℝ)/4 ≤ |E (fun i => f (run x (g i)) ^ 2) -
                        F (fun i => f (run x (g i)) ^ 2)|) :
    (k:ℝ) < 8 * (q:ℝ) * δ := by
  by_contra! h
  have point (i : X) : |f (run x (g i)) ^ 2 - f (trunc x (g i) k) ^ 2| ≤ (65:ℝ)/1024 :=
    truncated_detector hd hx hf (g i) (hg i) k hk (by rwa [ht])
  let p := fun i => f (run x (g i)) ^ 2
  let r := fun i => f (trunc x (g i) k) ^ 2
  have le₁ := abs_le.mp (he p r (65/1024) point)
  have le₂ := abs_le.mp (hf' p r (65/1024) point)
  change E r = F r at matched
  change (1:ℝ)/4 ≤ |E p - F p| at gap
  have alt : |E p - F p| ≤ (130:ℝ)/1024 := by
    rw [abs_le]
    constructor <;> linarith [le₁.1, le₁.2, le₂.1, le₂.2]
  linarith

/-- Combine the query estimate with a squared perturbation bound.
For k² ≥ cN this gives 128 q² ε > cN. -/
theorem joint_scale (q k : ℕ) {δ ε : ℝ}
    (budget : (k:ℝ) < 8 * (q:ℝ) * δ) (small : δ^2 ≤ 2*ε) :
    (k:ℝ)^2 < 128 * (q:ℝ)^2 * ε := by
  calc
    (k:ℝ)^2 < (8 * (q:ℝ) * δ)^2 :=
      pow_lt_pow_left₀ budget (by positivity) (by decide)
    _ = 64 * (q:ℝ)^2 * δ^2 := by ring
    _ ≤ 64 * (q:ℝ)^2 * (2*ε) := mul_le_mul_of_nonneg_left small (by positivity)
    _ = 128 * (q:ℝ)^2 * ε := by ring


/-- The squared change on the rotating plane. Apply this identity to
the real and imaginary coordinates separately. -/
theorem plane_change (c s x y : ℝ) (unit : c^2 + s^2 = 1) :
    (c*x - s*y - x)^2 + (s*x + c*y - y)^2 = 2*(1-c)*(x^2 + y^2) := by
  calc
    _ = (c^2 + s^2 + 1 - 2*c) * (x^2 + y^2) := by ring
    _ = _ := by rw [unit]; ring

theorem plane_budget {c s δ ε : ℝ} (hc : 0 ≤ c) (hc' : c ≤ 1)
    (unit : c^2 + s^2 = 1) (moved : δ^2 = 2*(1-c)) (mass : s^2 = ε) :
    δ^2 ≤ 2*ε := by
  nlinarith [mul_nonneg hc (sub_nonneg.mpr hc')]

theorem diluted_lower {X : Type} {c s δ ε : ℝ} (hd : 0 ≤ δ)
    (hc : 0 ≤ c) (hc' : c ≤ 1)
    (unit : c^2 + s^2 = 1) (moved : δ^2 = 2*(1-c)) (mass : s^2 = ε)
    {x : V} (hx : ‖x‖ ≤ 1) {f : V → ℝ} (hf : Detector f)
    (g : X → List (Step V)) (hg : ∀ i, ∀ a ∈ g i, Good δ a)
    (q k : ℕ) (hk : 5 ≤ k) (ht : ∀ i, (g i).length = q)
    {E F : (X → ℝ) → ℝ} (he : Stable E) (hf' : Stable F)
    (matched : E (fun i => f (trunc x (g i) k) ^ 2) =
               F (fun i => f (trunc x (g i) k) ^ 2))
    (gap : (1:ℝ)/4 ≤ |E (fun i => f (run x (g i)) ^ 2) -
                        F (fun i => f (run x (g i)) ^ 2)|) :
    (k:ℝ)^2 < 128 * (q:ℝ)^2 * ε :=
  joint_scale q k (query_bound hd hx hf g hg q k hk ht he hf' matched gap)
    (plane_budget hc hc' unit moved mass)

end Abilitesophi.Dilution
