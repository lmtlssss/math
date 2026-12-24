import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic

/-! A moving frame on the even sublattice. One step moves a right
walker by one unit. A left walker remains stationary. -/
noncomputable section
namespace Thread
variable {ι : Type*}

def Aligned (s : Finset ι) (c : ι → Bool) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, c i = c j

def flipSet [DecidableEq ι] (s : Finset ι) (c : ι → Bool) (i : ι) :=
  if i ∈ s then !(c i) else c i

def move (x : ι → ℤ) (c : ι → Bool) (i : ι) : ℤ :=
  x i + (if c i then 1 else 0)

def back (x : ι → ℤ) (c : ι → Bool) (i : ι) : ℤ :=
  x i - (if c i then 1 else 0)

def tr (x : ι → ℤ) (a : ℤ) (i : ι) := x i + a

@[simp] theorem move_back (x : ι → ℤ) (c : ι → Bool) : move (back x c) c = x := by
  ext i; simp [move, back]

@[simp] theorem back_move (x : ι → ℤ) (c : ι → Bool) : back (move x c) c = x := by
  ext i; simp [move, back]

theorem tr_move (x : ι → ℤ) (c : ι → Bool) (a : ℤ) :
    tr (move x c) a = move (tr x a) c := by
  ext i; simp [move, tr, add_right_comm]

def mass (f : (ι → ℤ) → (ι → Bool) → ℂ) (x : ι → ℤ) (c : ι → Bool) : ℝ :=
  ∑' a : ℤ, ‖f (tr x a) c‖^2

structure Flow (ι : Type) [Fintype ι] [DecidableEq ι] where
  f : ℕ → (ι → ℤ) → (ι → Bool) → ℂ
  g : ℕ → (ι → ℤ) → (ι → Bool) → ℂ
  ff : ∀ t, (Function.support (Function.uncurry (f t))).Finite
  fg : ∀ t, (Function.support (Function.uncurry (g t))).Finite
  step : ∀ t x c, f (t+1) (move x c) c = g t x c
  init : ∀ x c, f 0 x c ≠ 0 → x = 0
  bound : ∀ t, ∑' p : (ι → ℤ) × (ι → Bool), ‖f t p.1 p.2‖ ^ 2 ≤ 1
  singleton : ∀ t x i, (∀ j, x j = x i → j = i) → ∀ b : Bool,
    ∑ c, (if c i = b then ‖g t x c‖ ^ 2 else 0) =
    ∑ c, (if c i = b then ‖f t x c‖ ^ 2 else 0)

end Thread
namespace Thread
noncomputable section
def hop (b : Bool) : ℤ := if b then 1 else 0
def jump {α : Type} [AddCommGroup α] [One α] (b : Bool) : α := if b then 1 else -1
def evolve {ι α : Type} [AddCommGroup α] (v : Bool → α)
    (C : (ι → α) → ((ι → Bool) → ℂ) → (ι → Bool) → ℂ)
    (f : (ι → α) → (ι → Bool) → ℂ) : ℕ → (ι → α) → (ι → Bool) → ℂ
  | 0 => f
  | t+1 => fun x c =>
    let y := fun i => x i - v (c i)
    C y (evolve v C f t y) c

def startAt (ι : Type) [Fintype ι] [DecidableEq ι] {α : Type} [DecidableEq α]
    (a : α) (b : Bool) (x : ι → α) (c : ι → Bool) : ℂ :=
  if x = (fun _ => a) ∧ c = (fun _ => b) then 1 else 0
end
end Thread
