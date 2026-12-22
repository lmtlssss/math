import Std

/-!
Finite parity under reversible observation.

Bits are indexed from the head of a word. A mask selects a cylinder by
fixing some coordinates and leaving the others free. The additive laws
used for weights appear explicitly in the theorem statements.
-/

namespace Abilitesophi

inductive Word : Nat → Type where
  | nil : Word 0
  | cons {n : Nat} : Bool → Word n → Word (n + 1)

def zero : (n : Nat) → Word n
  | 0 => .nil
  | n + 1 => .cons false (zero n)

def parity : {n : Nat} → Word n → Bool
  | _, .nil => false
  | _, .cons b x => b ^^ parity x

/-- XOR the tail parity into the head, keeping every tail bit. -/
def transfer {n : Nat} : Word (n + 1) → Word (n + 1)
  | .cons a x => .cons (a ^^ parity x) x

theorem transfer_twice {n : Nat} (w : Word (n + 1)) :
    transfer (transfer w) = w := by
  cases w with
  | cons a x => simp [transfer]

theorem transfer_parity {n : Nat} (a : Bool) (x : Word n) :
    parity (transfer (.cons a x)) = a := by
  simp [transfer, parity]

/-- The bound on i certifies the flipped coordinate exists. -/
def toggle : {n : Nat} → Word n → Nat → Word n
  | _, .nil, _ => .nil
  | _, .cons b x, 0 => .cons (!b) x
  | _, .cons b x, i + 1 => .cons b (toggle x i)

theorem toggle_twice {n : Nat} (x : Word n) (i : Nat) :
    toggle (toggle x i) i = x := by
  induction x generalizing i with
  | nil => rfl
  | cons b x ih => cases i <;> simp [toggle, ih]

theorem toggle_parity {n : Nat} (x : Word n) (i : Nat) (hi : i < n) :
    parity (toggle x i) = !(parity x) := by
  induction x generalizing i with
  | nil => exact absurd hi (Nat.not_lt_zero _)
  | cons b x ih =>
    cases i with
    | zero => simp only [toggle, parity]; cases b <;> cases parity x <;> rfl
    | succ j =>
      simp only [toggle, parity, ih j (Nat.lt_of_succ_lt_succ hi)]
      cases b <;> cases parity x <;> rfl

inductive Mask : Nat → Type where
  | nil : Mask 0
  | fix {n : Nat} : Bool → Mask n → Mask (n + 1)
  | free {n : Nat} : Mask n → Mask (n + 1)

def holes : {n : Nat} → Mask n → Nat
  | _, .nil => 0
  | _, .fix _ m => holes m
  | _, .free m => holes m + 1

variable {R : Type} {n : Nat}

def law (e o : R) (w : Word n) : R :=
  if parity w then o else e

/-- Under the inverse map, the initial head becomes the final parity. -/
theorem inverse_readout (e o : R) (w : Word (n + 1)) :
    (match transfer w with | .cons a _ => if a then o else e) = law e o w := by
  cases w
  rfl

theorem law_zero (e o : R) (x : Word n) :
    law e o (.cons false x) = law e o x := by
  simp [law, parity]

theorem law_one (e o : R) (x : Word n) :
    law e o (.cons true x) = law o e x := by
  simp only [law, parity, Bool.true_xor]
  cases parity x <;> rfl

variable [Add R]

def marginal : {d : Nat} → (Word d → R) → Mask d → R
  | _, p, .nil => p .nil
  | _, p, .fix a m => marginal (fun x => p (.cons a x)) m
  | _, p, .free m =>
    marginal (fun x => p (.cons false x)) m +
    marginal (fun x => p (.cons true x)) m

/-- Repeated doubling, giving 2^k copies of a weight. -/
def copies : Nat → R → R
  | 0, a => a
  | k + 1, a => copies k a + copies k a

theorem complementary_sum (comm : ∀ a b : R, a + b = b + a)
    (m : Mask n) (e o : R) :
    marginal (law e o) m + marginal (law o e) m = copies (holes m) (e + o) := by
  induction m generalizing e o with
  | nil => rfl
  | fix a m ih =>
    cases a
    · simp only [marginal, holes, law_zero, ih e o]
    · simp only [marginal, holes, law_one, ih o e, comm o e]
  | free m ih =>
    simp only [marginal, holes, law_zero, law_one, copies, ih e o, ih o e, comm o e]

/-- If any bit is free, the cylinder mass depends only on its dimension. -/
theorem cylinder_mass (comm : ∀ a b : R, a + b = b + a)
    (m : Mask n) (h : 0 < holes m) (e o : R) :
    marginal (law e o) m = copies (holes m - 1) (e + o) := by
  induction m generalizing e o with
  | nil => exact absurd h (Nat.not_lt_zero _)
  | fix a m ih =>
    change 0 < holes m at h
    cases a
    · simp only [marginal, holes, law_zero, ih h e o]
    · simp only [marginal, holes, law_one, ih h o e, comm o e]
  | free m ih =>
    simp only [marginal, holes, law_zero, law_one, Nat.succ_sub_one]
    exact complementary_sum comm m e o

def edges (p : Word n → R) (c : R) : Prop :=
  ∀ (x : Word n) (i : Nat), i < n → p x + p (toggle x i) = c

theorem parity_edges (comm : ∀ a b : R, a + b = b + a) (e o : R) :
    edges (n := n) (law e o) (e + o) := by
  intro x i hi
  simp only [law, toggle_parity x i hi]
  cases parity x
  · rfl
  · exact comm o e

/-- Equal edge sums force a two-weight parity law throughout the cube. -/
theorem edge_rigidity (comm : ∀ a b : R, a + b = b + a)
    (cancel : ∀ a b c : R, a + b = a + c → b = c)
    (p : Word n → R) (e o : R) (base : p (zero n) = e)
    (edge : edges p (e + o)) (w : Word n) :
    p w = law e o w := by
  induction n with
  | zero =>
    cases w
    exact base
  | succ d ih =>
    have sub : ∀ x : Word d, p (.cons false x) = law e o x := by
      apply ih (fun x => p (.cons false x)) base
      intro x i hi
      exact edge (.cons false x) (i + 1) (Nat.succ_lt_succ hi)
    cases w with
    | cons b x =>
      cases b
      · rw [law_zero, sub]
      · have h := edge (.cons false x) 0 (Nat.zero_lt_succ d)
        change p (.cons false x) + p (.cons true x) = e + o at h
        apply cancel (p (.cons false x))
        rw [h, sub, law_one]
        simp only [law]
        cases parity x
        · rfl
        · exact comm e o

def point : {d : Nat} → Word d → Mask d
  | _, .nil => .nil
  | _, .cons b x => .fix b (point x)

def unfix : {d : Nat} → Word d → Nat → Mask d
  | _, .nil, _ => .nil
  | _, .cons _ x, 0 => .free (point x)
  | _, .cons b x, i + 1 => .fix b (unfix x i)

theorem point_holes (x : Word n) : holes (point x) = 0 := by
  induction x with
  | nil => rfl
  | cons b x ih => exact ih

theorem point_eval (p : Word n → R) (x : Word n) :
    marginal p (point x) = p x := by
  induction x with
  | nil => rfl
  | cons b x ih => exact ih (fun y => p (.cons b y))

theorem unfix_holes (x : Word n) (i : Nat) (hi : i < n) :
    holes (unfix x i) = 1 := by
  induction x generalizing i with
  | nil => exact absurd hi (Nat.not_lt_zero _)
  | cons b x ih =>
    cases i with
    | zero => simp [unfix, holes, point_holes]
    | succ j => exact ih j (Nat.lt_of_succ_lt_succ hi)

theorem unfix_eval (comm : ∀ a b : R, a + b = b + a)
    (p : Word n → R) (x : Word n) (i : Nat) (hi : i < n) :
    marginal p (unfix x i) = p x + p (toggle x i) := by
  induction x generalizing i with
  | nil => exact absurd hi (Nat.not_lt_zero _)
  | cons b x ih =>
    cases i with
    | zero =>
      simp only [unfix, marginal, point_eval, toggle]
      cases b
      · rfl
      · exact comm _ _
    | succ j => exact ih (fun y => p (.cons b y)) j (Nat.lt_of_succ_lt_succ hi)

/-- The masses on cylinders with one free bit determine every weight
    once the mass of the all-zero word is specified. -/
theorem marginal_rigidity (comm : ∀ a b : R, a + b = b + a)
    (cancel : ∀ a b c : R, a + b = a + c → b = c)
    (p : Word n → R) (e o : R) (base : p (zero n) = e) :
    (∀ m : Mask n, holes m = 1 → marginal p m = e + o) ↔
    p = law e o := by
  constructor
  · intro h
    funext w
    apply edge_rigidity comm cancel p e o base _ w
    intro x i hi
    rw [← unfix_eval comm p x i hi]
    exact h (unfix x i) (unfix_holes x i hi)
  · intro hp m hm
    rw [hp, cylinder_mass comm m (by omega) e o, hm]
    rfl

end Abilitesophi
