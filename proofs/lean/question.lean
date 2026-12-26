import Revertere

namespace Revertere.Ports

def sign : Bool → Int
  | false => 1
  | true => -1

/-- The first two input bits encode the signs. All remaining bits are
    workspace addresses and may have any length. A missing pair routes left. -/
def asks : DecisionProblem
  | 0, _ => false
  | 1, _ => false
  | _+2, x => darkPort (sign x.1, sign x.2.1)

def controller : Machine where
  states := 3
  first := 0
  table := fun i a _ =>
    match a with
    | none => .inl false
    | some b =>
      if i.val = 0 then .inr (if b then 2 else 1, .pop, .stay)
      else .inl (Bool.xor (decide (i.val = 2)) b)

theorem two_ticks (n : Nat) (x : qAddr n) :
    advance controller 2 (start controller n x) = .inl (asks n x) := by
  match n with
  | 0 => rfl
  | 1 => obtain ⟨b, _⟩ := x; cases b <;> rfl
  | k+2 =>
    obtain ⟨a, b, rest⟩ := x
    cases a <;> cases b <;> rfl

def decidePort : PolyWorkWitness asks := ⟨controller, ⟨2,0⟩, two_ticks⟩

theorem port_family (B : Nat) : InFQP B asks :=
  polyWork_subset_FQP B asks ⟨decidePort⟩

#print axioms two_ticks
#print axioms port_family
end Revertere.Ports

namespace Revertere.Readings

/-- A circuit carries both its forward operator and its inverse.
    The score can be the full output distribution. No flux premise. -/
theorem lift_reading {A Score : Type} {n : Nat} (B : Nat) (p : QProgram A n)
    (read : (qAddr n → A) → Score) (input : qAddr n → A) :
    boundaryExecute B p (read ∘ qJoin n) (qSplit n input) =
      (qSplit n input, read (qFlat p input), ⟨0, B⟩) := by
  unfold boundaryExecute
  dsimp only [Function.comp_apply]
  rw [qRun_rewind, qRead_run, qJoin_split]

/-- Every threshold or success criterion applied to the original reading
    holds unchanged after the lift. This is an equality of semantic readings.
    Evaluating a distribution is a separate computational operation. -/
theorem lift_criterion {A Score : Type} {n : Nat} (B : Nat) (p : QProgram A n)
    (read : (qAddr n → A) → Score) (input : qAddr n → A) (accept : Score → Prop) :
    accept (boundaryExecute B p (read ∘ qJoin n) (qSplit n input)).2.1 ↔
      accept (read (qFlat p input)) := by
  rw [lift_reading]

/-- The estimate concerns the answer. The borrowing contract concerns
    the other wires. Even exact answer statistics leave that contract open. -/
abbrev Wires := Bool × Bool × Bool
abbrev Run := Wires → Wires

def gate (turn : Bool) : ClPerm 3 where
  fwd := fun x => (x.1, x.2.1 ^^ turn, x.2.2.1 ^^ x.1, ())
  rev := fun x => (x.1, x.2.1 ^^ turn, x.2.2.1 ^^ x.1, ())
  left_inv := by
    rintro ⟨x, w, y, _⟩
    cases turn <;> cases x <;> cases w <;> cases y <;> rfl
  right_inv := by
    rintro ⟨x, w, y, _⟩
    cases turn <;> cases x <;> cases w <;> cases y <;> rfl

def runGate (turn : Bool) : Run := fun s =>
  let z := (gate turn).fwd (s.1, s.2.1, s.2.2, ())
  (z.1, z.2.1, z.2.2.1)

def answer (r : Run) (s : Wires) := (r s).2.2
def returned (r : Run) : Prop := ∀ s, (r s).1 = s.1 ∧ (r s).2.1 = s.2.1

theorem perfect_answer (turn x w : Bool) : answer (runGate turn) (x,w,false) = x := by
  cases x <;> rfl

theorem gate_inverse (turn : Bool) (s : Wires) :
    runGate turn (runGate turn s) = s := by
  obtain ⟨x,w,y⟩ := s
  cases turn <;> cases x <;> cases w <;> cases y <;> rfl

/-- The full evolution determines the answer on every input. Even on
    the two involutions, no rule on answer functions decides restoration. -/
theorem full_strictly_finer :
    (∃ project : Run → Wires → Bool, ∀ b s,
      project (runGate b) s = (runGate b s).2.2) ∧
    ¬ ∃ judge : (Wires → Bool) → Prop, ∀ b, judge (answer (runGate b)) ↔ returned (runGate b) := by
  refine ⟨⟨answer, fun _ _ => rfl⟩, ?_⟩
  rintro ⟨judge, spec⟩
  have good : returned (runGate false) := by
    rintro ⟨x,w,y⟩
    cases w <;> exact ⟨rfl, rfl⟩
  have same : answer (runGate false) = answer (runGate true) := rfl
  have h := (spec false).mpr good
  rw [same] at h
  have impossible := ((spec true).mp h (false,false,false)).2
  exact Bool.noConfusion impossible

/-- If arbitrary devices are allowed, the same output also fails to
    determine whether an inverse exists at all. -/
def resetWire : Run := fun s => (s.1, false, s.2.2 ^^ s.1)

theorem answer_forgets_inverse :
    answer resetWire = answer (runGate false) ∧
      (∃ undo : Run, ∀ s, undo (runGate false s) = s) ∧
      ¬ ∃ undo : Run, ∀ s, undo (resetWire s) = s := by
  refine ⟨rfl, ⟨runGate false, gate_inverse false⟩, ?_⟩
  rintro ⟨undo, h⟩
  have e : (false,false,false) = (false,true,false) :=
    (h (false,false,false)).symm.trans (h (false,true,false))
  cases e

/-- With the ordinary containments for decision problems, the proposed
    inclusion and equality force equality on all three membership tests. -/
theorem same_decisions {L : Type} (P B F : L → Prop)
    (pb : ∀ x, P x → B x) (bf : ∀ x, B x → F x) (fp : ∀ x, F x → P x) :
    ∀ x, (P x ↔ B x) ∧ (B x ↔ F x) :=
  fun x => ⟨⟨pb x, fun h => fp x (bf x h)⟩, ⟨bf x, fun h => pb x (fp x h)⟩⟩

#print axioms lift_reading
#print axioms lift_criterion
#print axioms perfect_answer
#print axioms gate_inverse
#print axioms full_strictly_finer
#print axioms answer_forgets_inverse
#print axioms same_decisions
end Revertere.Readings
