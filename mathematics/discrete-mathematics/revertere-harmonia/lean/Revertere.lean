/-! revertere harmonia: the calculus of the paper, with every theorem closed.

a place holds a number. a letter turns one place by what other places say. a word is letters in order, and its way back is
the same word read backwards with every letter inverted. nothing here asks what a letter's argument means: only which places
it reads. the theorems are named as in the paper. -/
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Revertere

abbrev State (P V : Type) := P → V

/-- a letter: the place it turns, the places it reads, what it reads from them, the turn and the turn undone -/
structure Letter (P V : Type) where
  target : P
  reads : List P
  arg : State P V → V
  op : V → V → V
  un : V → V → V

variable {P V : Type}

/-- two states say the same on every place of a list -/
def agree (L : List P) (s t : State P V) : Prop := ∀ p, p ∈ L → s p = t p

/-- a letter is lawful by its form alone: it does not read the place it turns, its argument is settled by the places it
names, and its two turns undo each other -/
structure Lawful (l : Letter P V) : Prop where
  apart : l.target ∉ l.reads
  form : ∀ s t, agree l.reads s t → l.arg s = l.arg t
  back : ∀ v a, l.un (l.op v a) a = v
  forth : ∀ v a, l.op (l.un v a) a = v

/-- the letter inverted -/
def inv (l : Letter P V) : Letter P V := { l with op := l.un, un := l.op }

theorem inv_inv (l : Letter P V) : inv (inv l) = l := by cases l; rfl

theorem lawful_inv {l : Letter P V} (h : Lawful l) : Lawful (inv l) := ⟨h.apart, h.form, h.forth, h.back⟩

section
variable [DecidableEq P]

def run (l : Letter P V) (s : State P V) : State P V :=
  fun p => if p = l.target then l.op (s p) (l.arg s) else s p

theorem run_at (l : Letter P V) (s : State P V) : run l s l.target = l.op (s l.target) (l.arg s) := by
  simp [run]

theorem run_off (l : Letter P V) (s : State P V) {p : P} (h : p ≠ l.target) : run l s p = s p := by
  simp [run, h]

theorem arg_run {l : Letter P V} (h : Lawful l) (s : State P V) : l.arg (run l s) = l.arg s :=
  h.form _ _ (fun p hp => run_off l s (fun e => h.apart (e ▸ hp)))

/-- theorem r0, the turn: a lawful letter followed by itself inverted leaves every place as it was -/
theorem run_inv {l : Letter P V} (h : Lawful l) (s : State P V) : run (inv l) (run l s) = s := by
  funext p
  by_cases hp : p = l.target
  · rw [hp]
    have h1 : run (inv l) (run l s) l.target = l.un (run l s l.target) (l.arg (run l s)) := run_at (inv l) (run l s)
    rw [h1, run_at l s, arg_run h s]
    exact h.back _ _
  · have hq : p ≠ (inv l).target := hp
    rw [run_off (inv l) (run l s) hq, run_off l s hp]

theorem inv_run {l : Letter P V} (h : Lawful l) (s : State P V) : run l (run (inv l) s) = s := by
  have := run_inv (lawful_inv h) s
  rwa [inv_inv] at this

/-- a word is run letter by letter -/
def runW (w : List (Letter P V)) (s : State P V) : State P V := w.foldl (fun t l => run l t) s

/-- the way back: the same word read backwards, every letter inverted -/
def back (w : List (Letter P V)) : List (Letter P V) := (w.map inv).reverse

theorem runW_append (u w : List (Letter P V)) (s : State P V) : runW (u ++ w) s = runW w (runW u s) := by
  simp [runW, List.foldl_append]

theorem back_cons (l : Letter P V) (w : List (Letter P V)) : back (l :: w) = back w ++ [inv l] := by
  simp [back]

theorem mem_back {w : List (Letter P V)} {m : Letter P V} (h : m ∈ back w) : ∃ l, l ∈ w ∧ m = inv l := by
  simp [back] at h
  obtain ⟨l, hl, e⟩ := h
  exact ⟨l, hl, e.symm⟩

/-- theorem r1, the way back: a lawful word and then its way back leave every place as it was -/
theorem returns : ∀ (w : List (Letter P V)), (∀ l, l ∈ w → Lawful l) → ∀ s : State P V, runW (back w) (runW w s) = s
  | [], _, s => by simp [back, runW]
  | l :: w, h, s => by
    have hl : Lawful l := h l (by simp)
    have hw : ∀ m, m ∈ w → Lawful m := fun m hm => h m (by simp [hm])
    calc runW (back (l :: w)) (runW (l :: w) s)
        = runW [inv l] (runW (back w) (runW w (run l s))) := by rw [back_cons, runW_append]; rfl
      _ = runW [inv l] (run l s) := by rw [returns w hw (run l s)]
      _ = s := run_inv hl s

/-- and the way back and then the word: so a lawful word is one to one and onto -/
theorem forth : ∀ (w : List (Letter P V)), (∀ l, l ∈ w → Lawful l) → ∀ s : State P V, runW w (runW (back w) s) = s
  | [], _, s => by simp [back, runW]
  | l :: w, h, s => by
    have hl : Lawful l := h l (by simp)
    have hw : ∀ m, m ∈ w → Lawful m := fun m hm => h m (by simp [hm])
    calc runW (l :: w) (runW (back (l :: w)) s)
        = runW w (run l (run (inv l) (runW (back w) s))) := by rw [back_cons, runW_append]; rfl
      _ = runW w (runW (back w) s) := by rw [inv_run hl]
      _ = s := forth w hw s

end

/-! the meeting: advancement and retardation, after ars hermetica and principia computandi monadica -/
section meeting
variable {S : Type}

def image (U : S → S) (A : S → Prop) : S → Prop := fun y => ∃ x, A x ∧ U x = y
def preimage (U : S → S) (B : S → Prop) : S → Prop := fun x => B (U x)

/-- the adjunction, which asks nothing of the evolution -/
theorem adjunction (U : S → S) (A B : S → Prop) : (∀ y, image U A y → B y) ↔ (∀ x, A x → preimage U B x) :=
  ⟨fun h x hx => h (U x) ⟨x, hx, rfl⟩, fun h _ ⟨x, hx, e⟩ => e ▸ h x hx⟩

/-- theorem r3, the meeting: where the evolution has a way back, retardation is the advancement of the way back -/
theorem retardation_is_advancement {U U' : S → S} (h1 : ∀ x, U' (U x) = x) (h2 : ∀ y, U (U' y) = y) (B : S → Prop) :
    preimage U B = image U' B := by
  funext x
  apply propext
  constructor
  · intro hB; exact ⟨U x, hB, h1 x⟩
  · intro ⟨y, hy, e⟩
    subst e
    show B (U (U' y))
    rw [h2]; exact hy

/-- and every state lies on one trajectory and no other -/
theorem one_way_through {U U' : S → S} (h1 : ∀ x, U' (U x) = x) (h2 : ∀ y, U (U' y) = y) (x : S) :
    ∃ z, U z = x ∧ ∀ z', U z' = x → z' = z :=
  ⟨U' x, h2 x, fun z' hz => by rw [← hz, h1]⟩

end meeting

section
variable [DecidableEq P]

/-- the places a word turns -/
def targets : List (Letter P V) → List P
  | [] => []
  | l :: w => l.target :: targets w

/-- the places a word turns or reads -/
def footprint : List (Letter P V) → List P
  | [] => []
  | l :: w => l.target :: (l.reads ++ footprint w)

theorem runW_off : ∀ (w : List (Letter P V)) (s : State P V) (p : P), p ∉ targets w → runW w s p = s p
  | [], _, _, _ => rfl
  | l :: w, s, p, h => by
    have h1 : p ≠ l.target := fun e => h (by simp [targets, e])
    have h2 : p ∉ targets w := fun e => h (by simp [targets, e])
    show runW w (run l s) p = s p
    rw [runW_off w (run l s) p h2, run_off l s h1]

theorem run_agree {l : Letter P V} (hl : Lawful l) {L : List P} (hL : ∀ q, q ∈ l.reads → q ∈ L) {s t : State P V}
    (h : agree L s t) : agree L (run l s) (run l t) := by
  intro p hp
  have ha : l.arg s = l.arg t := hl.form s t (fun q hq => h q (hL q hq))
  by_cases e : p = l.target
  · rw [e, run_at, run_at, ha, h l.target (e ▸ hp)]
  · rw [run_off l s e, run_off l t e]; exact h p hp

theorem runW_agree : ∀ (w : List (Letter P V)), (∀ l, l ∈ w → Lawful l) → ∀ (L : List P),
    (∀ l, l ∈ w → ∀ q, q ∈ l.reads → q ∈ L) → ∀ (s t : State P V), agree L s t → agree L (runW w s) (runW w t)
  | [], _, _, _, _, _, h => h
  | l :: w, hw, L, hL, s, t, h =>
    runW_agree w (fun m hm => hw m (by simp [hm])) L (fun m hm => hL m (by simp [hm])) (run l s) (run l t)
      (run_agree (hw l (by simp)) (hL l (by simp)) h)

theorem target_mem_footprint : ∀ (w : List (Letter P V)) (p : P), p ∈ targets w → p ∈ footprint w
  | [], _, h => by simp [targets] at h
  | l :: w, p, h => by
    simp [targets] at h
    rcases h with e | h
    · simp [footprint, e]
    · have := target_mem_footprint w p h
      simp [footprint, this]

theorem reads_mem_footprint : ∀ (w : List (Letter P V)) (l : Letter P V), l ∈ w → ∀ q, q ∈ l.reads → q ∈ footprint w
  | [], _, h, _, _ => by simp at h
  | m :: w, l, h, q, hq => by
    simp at h
    rcases h with e | h
    · subst e; simp [footprint, hq]
    · have := reads_mem_footprint w l h q hq
      simp [footprint, this]

theorem targets_append (u w : List (Letter P V)) : targets (u ++ w) = targets u ++ targets w := by
  induction u with
  | nil => rfl
  | cons l u ih => simp [targets, ih]

theorem mem_targets_back : ∀ (w : List (Letter P V)) (p : P), p ∈ targets (back w) → p ∈ targets w
  | [], _, h => by simp [back, targets] at h
  | l :: w, p, h => by
    rw [back_cons, targets_append] at h
    simp [targets, inv] at h
    rcases h with h | e
    · have := mem_targets_back w p h
      simp [targets, this]
    · simp [targets, e]

/-- theorem r4, what is lent comes back. let a braid b be any lawful word, and let a reading r turn no place the braid
turns or reads. after the braid, the reading and the braid's way back, every place the reading did not turn is as it was,
and what the reading turned stands as it was read -/
theorem lent_comes_back {b r : List (Letter P V)} (hb : ∀ l, l ∈ b → Lawful l)
    (apart : ∀ p, p ∈ targets r → p ∉ footprint b) (s : State P V) :
    (∀ p, p ∉ targets r → runW (back b) (runW r (runW b s)) p = s p) ∧
    (∀ p, p ∈ targets r → runW (back b) (runW r (runW b s)) p = runW r (runW b s) p) := by
  have hbb : ∀ m, m ∈ back b → Lawful m := fun m hm => by
    obtain ⟨l, hl, e⟩ := mem_back hm
    rw [e]; exact lawful_inv (hb l hl)
  have hreads : ∀ m, m ∈ back b → ∀ q, q ∈ m.reads → q ∈ footprint b := fun m hm q hq => by
    obtain ⟨l, hl, e⟩ := mem_back hm
    rw [e] at hq
    exact reads_mem_footprint b l hl q hq
  have h1 : agree (footprint b) (runW r (runW b s)) (runW b s) := fun p hp =>
    runW_off r (runW b s) p (fun hr => apart p hr hp)
  have h2 : agree (footprint b) (runW (back b) (runW r (runW b s))) (runW (back b) (runW b s)) :=
    runW_agree (back b) hbb (footprint b) hreads _ _ h1
  have h3 : runW (back b) (runW b s) = s := returns b hb s
  constructor
  · intro p hp
    by_cases hf : p ∈ footprint b
    · rw [h2 p hf, h3]
    · have hbt : p ∉ targets (back b) := fun h => hf (target_mem_footprint b p (mem_targets_back b p h))
      have hbt' : p ∉ targets b := fun h => hf (target_mem_footprint b p h)
      rw [runW_off (back b) _ p hbt, runW_off r _ p hp, runW_off b s p hbt']
  · intro p hp
    have hf : p ∉ footprint b := apart p hp
    have hbt : p ∉ targets (back b) := fun h => hf (target_mem_footprint b p (mem_targets_back b p h))
    exact runW_off (back b) _ p hbt

/-- two letters stand apart when neither turns a place the other turns or reads -/
def apartL (l m : Letter P V) : Prop := l.target ≠ m.target ∧ l.target ∉ m.reads ∧ m.target ∉ l.reads

theorem run_comm {l m : Letter P V} (hl : Lawful l) (hm : Lawful m) (h : apartL l m) (s : State P V) :
    run l (run m s) = run m (run l s) := by
  have a1 : l.arg (run m s) = l.arg s := hl.form _ _ (fun q hq => run_off m s (fun e => h.2.2 (e ▸ hq)))
  have a2 : m.arg (run l s) = m.arg s := hm.form _ _ (fun q hq => run_off l s (fun e => h.2.1 (e ▸ hq)))
  funext p
  by_cases hp : p = l.target
  · have hm' : l.target ≠ m.target := h.1
    rw [hp, run_at, a1, run_off m s hm', run_off m (run l s) hm', run_at]
  · by_cases hq : p = m.target
    · have hl' : m.target ≠ l.target := fun e => h.1 e.symm
      rw [hq, run_off l (run m s) hl', run_at, run_at, a2, run_off l s hl']
    · rw [run_off l _ hp, run_off m _ hq, run_off m _ hq, run_off l _ hp]

theorem run_runW_comm {l : Letter P V} (hl : Lawful l) : ∀ (w : List (Letter P V)), (∀ m, m ∈ w → Lawful m) →
    (∀ m, m ∈ w → apartL l m) → ∀ s : State P V, run l (runW w s) = runW w (run l s)
  | [], _, _, _ => rfl
  | m :: w, hw, h, s => by
    show run l (runW w (run m s)) = runW w (run m (run l s))
    rw [run_runW_comm hl w (fun x hx => hw x (by simp [hx])) (fun x hx => h x (by simp [hx])) (run m s),
        run_comm hl (hw m (by simp)) (h m (by simp)) s]

/-- theorem r5, harmony: two lawful words that stand apart may be run in either order -/
theorem harmony : ∀ (u w : List (Letter P V)), (∀ l, l ∈ u → Lawful l) → (∀ m, m ∈ w → Lawful m) →
    (∀ l, l ∈ u → ∀ m, m ∈ w → apartL l m) → ∀ s : State P V, runW u (runW w s) = runW w (runW u s)
  | [], _, _, _, _, _ => rfl
  | l :: u, w, hu, hw, h, s => by
    show runW u (run l (runW w s)) = runW w (runW u (run l s))
    rw [run_runW_comm (hu l (by simp)) w hw (h l (by simp)) s,
        harmony u w (fun x hx => hu x (by simp [hx])) hw (fun x hx => h x (by simp [hx])) (run l s)]

/-- a word run in every world of a nest -/
def lift {I : Type} (w : List (Letter P V)) (N : I → State P V) : I → State P V := fun i => runW w (N i)

/-- theorem r6, the octave: what returns in one world returns in every world of a nest, at any depth -/
theorem octave {I : Type} {w : List (Letter P V)} (h : ∀ l, l ∈ w → Lawful l) (N : I → State P V) :
    lift (back w) (lift w N) = N := by
  funext i; exact returns w h (N i)

end

/-- and the octave back: worlds that keep time together going out keep time together coming back. if p turns of the outer
world carried through the map are the map after q turns of the inner, the same holds for their ways back -/
theorem octave_back {X Y : Type} {A A' : X → X} {B B' : Y → Y} {E : Y → X} (h : ∀ y, A (E y) = E (B y))
    (hA : ∀ x, A' (A x) = x) (hB : ∀ y, B (B' y) = y) (y : Y) : A' (E y) = E (B' y) := by
  have e : A (E (B' y)) = E y := by rw [h (B' y), hB]
  rw [← e, hA]

section
variable [DecidableEq P]

/-! the contract: an ordinary program, which writes over what it had, kept by a braid, which loses nothing -/

/-- a way of laying one number over another that a second laying undoes, with a nothing that leaves a number as it is -/
structure Mix (V : Type) where
  zero : V
  mix : V → V → V
  left : ∀ a, mix zero a = a
  self : ∀ v a, mix (mix v a) a = v

/-- one instruction of an ordinary program: a wire takes what a rule makes of the places it reads -/
structure Ins (P V : Type) where
  wire : P
  reads : List P
  f : State P V → V

structure Sound (i : Ins P V) : Prop where
  apart : i.wire ∉ i.reads
  form : ∀ s t, agree i.reads s t → i.f s = i.f t

/-- the ordinary machine: the wire is written over -/
def step (i : Ins P V) (s : State P V) : State P V := fun p => if p = i.wire then i.f s else s p
def exec (prog : List (Ins P V)) (s : State P V) : State P V := prog.foldl (fun t i => step i t) s

/-- the reversible lift of the instruction -/
def letter (M : Mix V) (i : Ins P V) : Letter P V :=
  { target := i.wire, reads := i.reads, arg := i.f, op := M.mix, un := M.mix }
def braid (M : Mix V) (prog : List (Ins P V)) : List (Letter P V) := prog.map (letter M)

theorem lawful_letter (M : Mix V) {i : Ins P V} (h : Sound i) : Lawful (letter M i) :=
  ⟨h.apart, h.form, M.self, M.self⟩

/-- every letter of a braid is its own inverse, so the braid's way back is the braid read backwards -/
theorem palindrome (M : Mix V) : ∀ prog : List (Ins P V), back (braid M prog) = (braid M prog).reverse
  | [] => rfl
  | i :: rest => by
    have e : inv (letter M i) = letter M i := rfl
    show back (letter M i :: braid M rest) = (letter M i :: braid M rest).reverse
    rw [back_cons, palindrome M rest, e, List.reverse_cons]

/-- each wire is given once -/
def Straight : List (Ins P V) → Prop
  | [] => True
  | i :: rest => (∀ j, j ∈ rest → j.wire ≠ i.wire) ∧ Straight rest

/-- on wires that are nothing, the braid makes what the ordinary machine makes -/
theorem braid_computes (M : Mix V) : ∀ (prog : List (Ins P V)), Straight prog → ∀ s : State P V,
    (∀ i, i ∈ prog → s i.wire = M.zero) → runW (braid M prog) s = exec prog s
  | [], _, _, _ => rfl
  | i :: rest, hs, s, hz => by
    have ⟨hd, hr⟩ : (∀ j, j ∈ rest → j.wire ≠ i.wire) ∧ Straight rest := hs
    have e : run (letter M i) s = step i s := by
      funext p
      simp only [run, step, letter]
      by_cases hp : p = i.wire
      · subst hp
        simp [hz i (by simp), M.left]
      · simp [hp]
    have hz' : ∀ j, j ∈ rest → step i s j.wire = M.zero := fun j hj => by
      have hne : j.wire ≠ i.wire := hd j hj
      simp [step, hne, hz j (by simp [hj])]
    show runW (braid M rest) (run (letter M i) s) = exec rest (step i s)
    rw [e]
    exact braid_computes M rest hr (step i s) hz'

/-- theorem r7, the contract kept. lay an ordinary program on wires that are nothing, read, and take the braid back.
what was read is what the ordinary machine would have handed on, and every place the reading did not turn is as it was:
the wires are nothing again and what was handed in is unchanged -/
theorem contract_kept (M : Mix V) {prog : List (Ins P V)} (hs : Straight prog) (hsound : ∀ i, i ∈ prog → Sound i)
    {r : List (Letter P V)} (apart : ∀ p, p ∈ targets r → p ∉ footprint (braid M prog))
    (s : State P V) (hz : ∀ i, i ∈ prog → s i.wire = M.zero) :
    (∀ p, p ∉ targets r → runW (back (braid M prog)) (runW r (runW (braid M prog) s)) p = s p) ∧
    (∀ p, p ∈ targets r → runW (back (braid M prog)) (runW r (runW (braid M prog) s)) p = runW r (exec prog s) p) := by
  have hb : ∀ l, l ∈ braid M prog → Lawful l := fun l hl => by
    simp [braid] at hl
    obtain ⟨i, hi, e⟩ := hl
    rw [← e]; exact lawful_letter M (hsound i hi)
  have hc := braid_computes M prog hs s hz
  obtain ⟨h1, h2⟩ := lent_comes_back hb apart s
  exact ⟨h1, fun p hp => by rw [h2 p hp, hc]⟩

end

/-! the fixed law: one word, set before any program is laid in the places, run date after date. after the fixed-law
line of j. "greebledmind" a. -/
section fixed
variable [DecidableEq P]

/-- a law run for k dates -/
def dates (w : List (Letter P V)) : Nat → State P V → State P V
  | 0, s => s
  | k + 1, s => dates w k (runW w s)

theorem dates_succ (w : List (Letter P V)) : ∀ (k : Nat) (s : State P V), dates w (k + 1) s = runW w (dates w k s)
  | 0, _ => rfl
  | k + 1, s => by
    show dates w (k + 1) (runW w s) = runW w (dates w k (runW w s))
    exact dates_succ w k (runW w s)

/-- theorem r8, the fixed law: k dates of a lawful word and then k dates of its way back leave every place as it was -/
theorem fixed_law_returns {w : List (Letter P V)} (h : ∀ l, l ∈ w → Lawful l) : ∀ (k : Nat) (s : State P V),
    dates (back w) k (dates w k s) = s
  | 0, _ => rfl
  | k + 1, s => by
    show dates (back w) k (runW (back w) (dates w (k + 1) s)) = s
    rw [dates_succ, returns w h, fixed_law_returns h k s]

end fixed

/-- a map taken n times -/
def iter {X : Type} (f : X → X) : Nat → X → X
  | 0, x => x
  | n + 1, x => iter f n (f x)

/-- and the contract composes. if every crossing from a boundary ends on a boundary and reads as one step of the
ordinary machine, n crossings read as n steps -/
theorem trace_kept {S M : Type} (cross : S → S) (D : S → M) (F : M → M) (B : S → Prop)
    (h : ∀ s, B s → B (cross s) ∧ D (cross s) = F (D s)) :
    ∀ (n : Nat) (s : S), B s → B (iter cross n s) ∧ D (iter cross n s) = iter F n (D s)
  | 0, _, hb => ⟨hb, rfl⟩
  | n + 1, s, hb => by
    have ⟨hb', e⟩ := h s hb
    have ⟨hb'', e'⟩ := trace_kept cross D F B h n (cross s) hb'
    refine ⟨hb'', ?_⟩
    show D (iter cross n (cross s)) = iter F n (F (D s))
    rw [e', e]

/-! the bow: every bijection of a world is a word, and the word is strung of the bijection and of its way back -/
section bow

/-- places that are all different -/
def Distinct {I : Type} : List I → Prop
  | [] => True
  | a :: rest => (∀ b, b ∈ rest → b ≠ a) ∧ Distinct rest

theorem mem_targets_map {I Q : Type} [DecidableEq Q] (mk : I → Letter Q V) :
    ∀ (ps : List I) (z : Q), z ∈ targets (ps.map mk) → ∃ b, b ∈ ps ∧ (mk b).target = z
  | [], z, h => by simp [targets] at h
  | a :: rest, z, h => by
    have h' : z = (mk a).target ∨ z ∈ targets (rest.map mk) := by simpa [targets] using h
    rcases h' with e | h'
    · exact ⟨a, by simp, e.symm⟩
    · obtain ⟨b, hb, e⟩ := mem_targets_map mk rest z h'
      exact ⟨b, by simp [hb], e⟩

theorem off_map {I Q : Type} [DecidableEq Q] (mk : I → Letter Q V) (ps : List I) (s : State Q V) (z : Q)
    (h : ∀ p, p ∈ ps → (mk p).target ≠ z) : runW (ps.map mk) s z = s z :=
  runW_off _ _ _ (fun hz => by
    obtain ⟨b, hb, e⟩ := mem_targets_map mk ps z hz
    exact h b hb e)

/-- letters that turn different places, none of which any of them reads, turn them all at once -/
theorem together {I Q : Type} [DecidableEq Q] (mk : I → Letter Q V) :
    ∀ (ps : List I), Distinct ps → (∀ p, p ∈ ps → Lawful (mk p)) →
    (∀ p, p ∈ ps → ∀ q, q ∈ ps → (mk q).target ∉ (mk p).reads) →
    (∀ p, p ∈ ps → ∀ q, q ∈ ps → (mk p).target = (mk q).target → p = q) →
    ∀ (s : State Q V) (p : I), p ∈ ps →
      runW (ps.map mk) s (mk p).target = (mk p).op (s (mk p).target) ((mk p).arg s)
  | [], _, _, _, _, _, _, hp => by simp at hp
  | a :: rest, hd, hl, hr, hi, s, p, hp => by
    have ⟨hda, hdr⟩ : (∀ b, b ∈ rest → b ≠ a) ∧ Distinct rest := hd
    show runW (rest.map mk) (run (mk a) s) (mk p).target = _
    rcases List.mem_cons.mp hp with e | hin
    · rw [e]
      have hoff : (mk a).target ∉ targets (rest.map mk) := fun h => by
        obtain ⟨b, hb, e'⟩ := mem_targets_map mk rest _ h
        exact hda b hb (hi b (by simp [hb]) a (by simp) e')
      rw [runW_off _ _ _ hoff, run_at]
    · have hne : (mk p).target ≠ (mk a).target := fun e => hda p hin (hi p hp a (by simp) e)
      have harg : (mk p).arg (run (mk a) s) = (mk p).arg s :=
        (hl p hp).form _ _ (fun q hq => run_off _ _ (fun e => hr p hp a (by simp) (e ▸ hq)))
      rw [together mk rest hdr (fun x hx => hl x (by simp [hx])) (fun x hx y hy => hr x (by simp [hx]) y (by simp [hy]))
        (fun x hx y hy => hi x (by simp [hx]) y (by simp [hy])) (run (mk a) s) p hin, run_off _ _ hne, harg]

theorem mix_same (M : Mix V) (a : V) : M.mix a a = M.zero := by
  have h := M.self M.zero a
  rw [M.left] at h
  exact h

variable [DecidableEq P]

/-- a world and, beside it, as many places again -/
def both (a b : State P V) : State (Sum P P) V := fun z => match z with
  | .inl p => a p
  | .inr p => b p

/-- a state of the world laid beside lent places that are nothing -/
def lay (M : Mix V) (x : State P V) : State (Sum P P) V := both x (fun _ => M.zero)

/-- the four letters of the bow at one place: lay f of the world on the lent place, unlay the world's place by g of what
was lent, and let the two change hands -/
def out (M : Mix V) (ps : List P) (F : State P V → State P V) (p : P) : Letter (Sum P P) V :=
  letter M ⟨.inr p, ps.map .inl, fun s => F (fun q => s (.inl q)) p⟩
def home (M : Mix V) (ps : List P) (G : State P V → State P V) (p : P) : Letter (Sum P P) V :=
  letter M ⟨.inl p, ps.map .inr, fun s => G (fun q => s (.inr q)) p⟩
def over (M : Mix V) (p : P) : Letter (Sum P P) V := letter M ⟨.inl p, [.inr p], fun s => s (.inr p)⟩
def clear (M : Mix V) (p : P) : Letter (Sum P P) V := letter M ⟨.inr p, [.inl p], fun s => s (.inl p)⟩

def bow (M : Mix V) (ps : List P) (F G : State P V → State P V) : List (Letter (Sum P P) V) :=
  ps.map (out M ps F) ++ (ps.map (home M ps G) ++ (ps.map (over M) ++ ps.map (clear M)))

theorem lawful_out (M : Mix V) (ps : List P) (hall : ∀ p, p ∈ ps) (F : State P V → State P V) (p : P) :
    Lawful (out M ps F p) := by
  unfold out
  exact lawful_letter M ⟨by simp, fun s t h => by
    have e : (fun q => s (.inl q)) = (fun q => t (.inl q)) :=
      funext (fun q => h _ (List.mem_map.mpr ⟨q, hall q, rfl⟩))
    show F (fun q => s (.inl q)) p = F (fun q => t (.inl q)) p
    rw [e]⟩

theorem lawful_home (M : Mix V) (ps : List P) (hall : ∀ p, p ∈ ps) (G : State P V → State P V) (p : P) :
    Lawful (home M ps G p) := by
  unfold home
  exact lawful_letter M ⟨by simp, fun s t h => by
    have e : (fun q => s (.inr q)) = (fun q => t (.inr q)) :=
      funext (fun q => h _ (List.mem_map.mpr ⟨q, hall q, rfl⟩))
    show G (fun q => s (.inr q)) p = G (fun q => t (.inr q)) p
    rw [e]⟩

theorem lawful_over (M : Mix V) (p : P) : Lawful (over M p) := by
  unfold over
  exact lawful_letter M ⟨by simp, fun s t h => h _ (by simp)⟩

theorem lawful_clear (M : Mix V) (p : P) : Lawful (clear M p) := by
  unfold clear
  exact lawful_letter M ⟨by simp, fun s t h => h _ (by simp)⟩

theorem bow_length (M : Mix V) (ps : List P) (F G : State P V → State P V) : (bow M ps F G).length = 4 * ps.length := by
  simp [bow]; omega

/-- theorem r9, the bow. let a world have as many lent places as it has places, and let f be a map of its states with
a way back g. the bow of f and g is a lawful word of four letters for each place. it carries the world at x, beside lent
places that are nothing, to the world at f x beside lent places that are nothing -/
theorem the_bow (M : Mix V) (ps : List P) (hd : Distinct ps) (hall : ∀ p, p ∈ ps)
    (F G : State P V → State P V) (hGF : ∀ x, G (F x) = x) :
    (∀ l, l ∈ bow M ps F G → Lawful l) ∧ ∀ x : State P V, runW (bow M ps F G) (lay M x) = lay M (F x) := by
  constructor
  · intro l hl
    simp only [bow, List.mem_append, List.mem_map] at hl
    rcases hl with ⟨p, _, rfl⟩ | ⟨p, _, rfl⟩ | ⟨p, _, rfl⟩ | ⟨p, _, rfl⟩
    · exact lawful_out M ps hall F p
    · exact lawful_home M ps hall G p
    · exact lawful_over M p
    · exact lawful_clear M p
  · intro x
    have e1 : runW (ps.map (out M ps F)) (both x (fun _ => M.zero)) = both x (F x) := by
      funext z
      cases z with
      | inl p => exact off_map _ _ _ _ (fun q _ h => by simp [out, letter] at h)
      | inr p =>
        have h := together (out M ps F) ps hd (fun q _ => lawful_out M ps hall F q)
          (fun a _ b _ => by simp [out, letter]) (fun a _ b _ h => by simpa [out, letter] using h)
          (both x (fun _ => M.zero)) p (hall p)
        have h' : runW (ps.map (out M ps F)) (both x (fun _ => M.zero)) (.inr p) = M.mix M.zero (F x p) := h
        exact h'.trans (M.left _)
    have e2 : runW (ps.map (home M ps G)) (both x (F x)) = both (fun _ => M.zero) (F x) := by
      funext z
      cases z with
      | inr p => exact off_map _ _ _ _ (fun q _ h => by simp [home, letter] at h)
      | inl p =>
        have h := together (home M ps G) ps hd (fun q _ => lawful_home M ps hall G q)
          (fun a _ b _ => by simp [home, letter]) (fun a _ b _ h => by simpa [home, letter] using h)
          (both x (F x)) p (hall p)
        have h' : runW (ps.map (home M ps G)) (both x (F x)) (.inl p) = M.mix (x p) (G (F x) p) := h
        rw [hGF] at h'
        exact h'.trans (mix_same M _)
    have e3 : runW (ps.map (over M)) (both (fun _ => M.zero) (F x)) = both (F x) (F x) := by
      funext z
      cases z with
      | inr p => exact off_map _ _ _ _ (fun q _ h => by simp [over, letter] at h)
      | inl p =>
        have h := together (over M) ps hd (fun q _ => lawful_over M q)
          (fun a _ b _ => by simp [over, letter]) (fun a _ b _ h => by simpa [over, letter] using h)
          (both (fun _ => M.zero) (F x)) p (hall p)
        have h' : runW (ps.map (over M)) (both (fun _ => M.zero) (F x)) (.inl p) = M.mix M.zero (F x p) := h
        exact h'.trans (M.left _)
    have e4 : runW (ps.map (clear M)) (both (F x) (F x)) = both (F x) (fun _ => M.zero) := by
      funext z
      cases z with
      | inl p => exact off_map _ _ _ _ (fun q _ h => by simp [clear, letter] at h)
      | inr p =>
        have h := together (clear M) ps hd (fun q _ => lawful_clear M q)
          (fun a _ b _ => by simp [clear, letter]) (fun a _ b _ h => by simpa [clear, letter] using h)
          (both (F x) (F x)) p (hall p)
        have h' : runW (ps.map (clear M)) (both (F x) (F x)) (.inr p) = M.mix (F x p) (F x p) := h
        exact h'.trans (mix_same M _)
    show runW (bow M ps F G) (both x (fun _ => M.zero)) = both (F x) (fun _ => M.zero)
    unfold bow
    rw [runW_append, runW_append, runW_append, e1, e2, e3, e4]

end bow

/-! one: a word strung against its own turn. what is at variance with itself agrees with itself -/
section one

/-- an alphabet whose every glyph can be turned, and turned again is as it was -/
structure Turned (A : Type) where
  t : A → A
  tt : ∀ a, t (t a) = a

variable {A : Type}

/-- the turn of a word: read from the other side, backwards with every glyph turned -/
def turn (T : Turned A) (w : List A) : List A := (w.map T.t).reverse

theorem length_turn (T : Turned A) (w : List A) : (turn T w).length = w.length := by simp [turn]

theorem turn_append (T : Turned A) (u w : List A) : turn T (u ++ w) = turn T w ++ turn T u := by simp [turn]

theorem turn_turn (T : Turned A) : ∀ w : List A, turn T (turn T w) = w
  | [] => rfl
  | a :: w => by
    have h : turn T (a :: w) = turn T w ++ [T.t a] := by simp [turn]
    rw [h, turn_append, turn_turn T w]
    simp [turn, T.tt]

/-- the harmonious function: a word strung against its own turn -/
def strung (T : Turned A) (w : List A) : List A := w ++ turn T w

/-- at variance with itself, it agrees with itself: the strung word is its own turn -/
theorem strung_agrees (T : Turned A) (w : List A) : turn T (strung T w) = strung T w := by
  unfold strung; rw [turn_append, turn_turn]

/-- with a reading in the middle, turning the sentence turns only the reading -/
theorem strung_read (T : Turned A) (w r : List A) :
    turn T (w ++ (r ++ turn T w)) = w ++ (turn T r ++ turn T w) := by
  rw [turn_append, turn_append, turn_turn, List.append_assoc]

/-- a strung word is strung of one word only -/
theorem strung_one_word (T : Turned A) (u v : List A) (h : strung T u = strung T v) : u = v := by
  have hl : u.length = v.length := by
    have := congrArg List.length h
    simp only [strung, List.length_append, length_turn] at this
    omega
  exact (List.append_inj h hl).1

/-- every word of even length that is its own turn is a word strung against its turn -/
theorem even_self_turned (T : Turned A) (w : List A) (h : turn T w = w) (he : w.length % 2 = 0) :
    ∃ u, w = strung T u := by
  refine ⟨w.take (w.length / 2), ?_⟩
  have hw : w.take (w.length / 2) ++ w.drop (w.length / 2) = w := List.take_append_drop _ _
  have h2 : turn T (w.drop (w.length / 2)) ++ turn T (w.take (w.length / 2))
      = w.take (w.length / 2) ++ w.drop (w.length / 2) := by
    rw [← turn_append, hw, h]
  have hl : (turn T (w.drop (w.length / 2))).length = (w.take (w.length / 2)).length := by
    simp only [length_turn, List.length_drop, List.length_take]
    omega
  have e := (List.append_inj h2 hl).2
  unfold strung
  rw [e, hw]

/-- the numerals, as glyphs. nought, one and eight turn into themselves, six and nine into each other, two and seven
into each other, and three, four and five into glyphs that are no numeral -/
inductive Glyph where
  | g0 | g1 | g2 | g3 | g4 | g5 | g6 | g7 | g8 | g9 | t3 | t4 | t5
  deriving DecidableEq

def halfTurn : Glyph → Glyph
  | .g0 => .g0 | .g1 => .g1 | .g8 => .g8 | .g6 => .g9 | .g9 => .g6 | .g2 => .g7 | .g7 => .g2
  | .g3 => .t3 | .t3 => .g3 | .g4 => .t4 | .t4 => .g4 | .g5 => .t5 | .t5 => .g5

def numerals : Turned Glyph := ⟨halfTurn, fun a => by cases a <;> rfl⟩

/-- the row of the figure: 29, and 29 turned, which reads 67 -/
theorem the_row : strung numerals [.g2, .g9] = [.g2, .g9, .g6, .g7] := rfl

section
variable [DecidableEq P]

/-- the letters of the calculus are such an alphabet, and the way back is the turn -/
def letters (P V : Type) : Turned (Letter P V) := ⟨inv, inv_inv⟩

theorem back_is_turn (w : List (Letter P V)) : back w = turn (letters P V) w := rfl

/-- theorem r10, one: a lawful word strung against its own turn leaves every place as it was -/
theorem one {w : List (Letter P V)} (h : ∀ l, l ∈ w → Lawful l) (s : State P V) :
    runW (strung (letters P V) w) s = s := by
  show runW (w ++ back w) s = s
  rw [runW_append, returns w h]

/-- a lawful word that is its own turn undoes itself -/
theorem self_turned_undoes_itself {w : List (Letter P V)} (h : ∀ l, l ∈ w → Lawful l) (hb : back w = w)
    (s : State P V) : runW w (runW w s) = s := by
  have := returns w h s
  rw [hb] at this
  exact this

/-- and if its length is even it leaves every place as it was -/
theorem self_turned_even_is_one {w : List (Letter P V)} (h : ∀ l, l ∈ w → Lawful l) (hb : back w = w)
    (he : w.length % 2 = 0) (s : State P V) : runW w s = s := by
  obtain ⟨u, e⟩ := even_self_turned (letters P V) w hb he
  have hu : ∀ l, l ∈ u → Lawful l := fun l hl => h l (by rw [e]; unfold strung; simp [hl])
  rw [e]
  exact one hu s

/-- take what one place says from another -/
def take (x y : P) : Letter P Int :=
  { target := y, reads := [x], arg := fun s => s x, op := fun v a => v - a, un := fun v a => v + a }

/-- give what one place says to another -/
def give (x y : P) : Letter P Int := inv (take x y)

theorem lawful_take {x y : P} (h : x ≠ y) : Lawful (take x y) :=
  ⟨fun hm => h (Eq.symm (show y = x by simpa [take] using hm)), fun s t hst => hst x (by simp [take]),
   fun v a => Int.sub_add_cancel v a, fun v a => Int.add_sub_cancel v a⟩

/-- a word of takings and givings: (true, x, y) takes x from y, (false, x, y) gives x to y -/
def moved (w : List (Bool × P × P)) : List (Letter P Int) :=
  w.map (fun m => if m.1 then take m.2.1 m.2.2 else give m.2.1 m.2.2)

theorem lawful_moved (w : List (Bool × P × P)) (h : ∀ m, m ∈ w → m.2.1 ≠ m.2.2) :
    ∀ l, l ∈ moved w → Lawful l := by
  intro l hl
  simp only [moved, List.mem_map] at hl
  obtain ⟨m, hm, rfl⟩ := hl
  cases hb : m.1
  · exact lawful_inv (lawful_take (h m hm))
  · exact lawful_take (h m hm)

/-- a taking keeps every common measure of the places: what measures them all before measures them all after -/
theorem take_keeps {x y : P} (h : x ≠ y) (s : State P Int) (d : Int) :
    (∀ p, d ∣ s p) ↔ (∀ p, d ∣ run (take x y) s p) := by
  have ey : run (take x y) s y = s y - s x := run_at _ _
  have ex : run (take x y) s x = s x := run_off _ _ h
  constructor
  · intro hs p
    by_cases hp : p = y
    · rw [hp, ey]; exact Int.dvd_sub (hs y) (hs x)
    · rw [run_off _ _ hp]; exact hs p
  · intro hs p
    by_cases hp : p = y
    · have h1 := hs y
      have h2 := hs x
      rw [ey] at h1
      rw [ex] at h2
      have h3 := Int.dvd_add h1 h2
      rw [Int.sub_add_cancel] at h3
      rw [hp]; exact h3
    · have h1 := hs p
      rw [run_off _ _ hp] at h1
      exact h1

theorem give_keeps {x y : P} (h : x ≠ y) (s : State P Int) (d : Int) :
    (∀ p, d ∣ s p) ↔ (∀ p, d ∣ run (give x y) s p) := by
  have ey : run (give x y) s y = s y + s x := run_at _ _
  have ex : run (give x y) s x = s x := run_off _ _ h
  constructor
  · intro hs p
    by_cases hp : p = y
    · rw [hp, ey]; exact Int.dvd_add (hs y) (hs x)
    · rw [run_off _ _ hp]; exact hs p
  · intro hs p
    by_cases hp : p = y
    · have h1 := hs y
      have h2 := hs x
      rw [ey] at h1
      rw [ex] at h2
      have h3 := Int.dvd_sub h1 h2
      rw [Int.add_sub_cancel] at h3
      rw [hp]; exact h3
    · have h1 := hs p
      rw [run_off _ _ hp] at h1
      exact h1

/-- and so does any word of takings and givings -/
theorem moved_keeps : ∀ (w : List (Bool × P × P)), (∀ m, m ∈ w → m.2.1 ≠ m.2.2) → ∀ (s : State P Int) (d : Int),
    (∀ p, d ∣ s p) ↔ (∀ p, d ∣ runW (moved w) s p)
  | [], _, _, _ => Iff.rfl
  | m :: w, h, s, d => by
    have hm := h m (by simp)
    have step : (∀ p, d ∣ s p) ↔ (∀ p, d ∣ run (if m.1 then take m.2.1 m.2.2 else give m.2.1 m.2.2) s p) := by
      cases hb : m.1
      · exact give_keeps hm s d
      · exact take_keeps hm s d
    have rest := moved_keeps w (fun x hx => h x (by simp [hx]))
      (run (if m.1 then take m.2.1 m.2.2 else give m.2.1 m.2.2) s) d
    exact step.trans rest

end

/-- the three marks of the figure: the place that stands above and below, the word, and the word turned -/
inductive Mark where
  | place | word | turned
  deriving DecidableEq

/-- the figure as a sentence. the word is taken from its turn. the place goes down by the word, and is taken from the
turn. the place comes up by the word, and is taken from the turn -/
def figure : List (Bool × Mark × Mark) :=
  [(true, .word, .turned), (false, .word, .place), (true, .place, .turned), (true, .word, .place),
   (true, .place, .turned)]

def before : State Mark Int := fun m => match m with
  | .place => 4 | .word => 29 | .turned => 67
def after : State Mark Int := fun m => match m with
  | .place => 4 | .word => 29 | .turned => 1

theorem figure_lawful : ∀ l, l ∈ moved figure → Lawful l := lawful_moved figure (by decide)

/-- 67 less 29, less 33, less 4, is 1; and the place and the word are as they were -/
theorem figure_down : runW (moved figure) before = after := by
  funext m; cases m <;> rfl

/-- and the way back strings the turn from the unit -/
theorem figure_up : runW (back (moved figure)) after = before := by
  funext m; cases m <;> rfl

/-- the stops: 38; the place gone down to 33; 5; the place come up to 4 -/
theorem figure_stops :
    runW (moved (figure.take 1)) before .turned = 38 ∧ runW (moved (figure.take 2)) before .place = 33 ∧
    runW (moved (figure.take 3)) before .turned = 5 ∧ runW (moved (figure.take 4)) before .place = 4 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- a unit is left: whatever measures the place, the word and the word turned measures one -/
theorem a_unit_is_left (d : Int) (h4 : d ∣ 4) (h29 : d ∣ 29) (h67 : d ∣ 67) : d ∣ 1 := by
  have h := (moved_keeps figure (by decide) before d).mp (fun m => by cases m; exact h4; exact h29; exact h67)
  have h1 := h .turned
  rw [figure_down] at h1
  exact h1

end one

/-! the lyre: the figure counted by twelves, as an octave is counted in semitones. the word is a fourth and its turn a fifth,
and together they are whole octaves. the turn is two mirrors: one across, which musicians call the retrograde, and one down,
which they call the inversion -/
section lyre

/-- what a numeral says -/
def digit : Glyph → Nat
  | .g0 => 0 | .g1 => 1 | .g2 => 2 | .g3 => 3 | .g4 => 4 | .g5 => 5 | .g6 => 6 | .g7 => 7 | .g8 => 8 | .g9 => 9
  | .t3 | .t4 | .t5 => 0

/-- the numeral that says a number under ten -/
def glyph : Nat → Glyph
  | 0 => .g0 | 1 => .g1 | 2 => .g2 | 3 => .g3 | 4 => .g4 | 5 => .g5 | 6 => .g6 | 7 => .g7 | 8 => .g8 | _ => .g9

/-- the number a word of numerals reads -/
def number : List Glyph → Nat := List.foldl (fun n g => 10 * n + digit g) 0

/-- a number under a thousand, written in numerals -/
def written (n : Nat) : List Glyph :=
  if n < 10 then [glyph n] else if n < 100 then [glyph (n / 10), glyph (n % 10)]
  else [glyph (n / 100), glyph (n / 10 % 10), glyph (n % 10)]

/-- the numerals of a word of two glyphs that turns into a word of two glyphs: those that turn into numerals, less the nought -/
def turners : List Glyph := [.g1, .g2, .g6, .g7, .g8, .g9]

/-- the whole of two glyphs: the number of their words, and the square of ten -/
def whole : Nat := 100

/-- theorem r11 (c), for the figure. the word and its turn come to 96, the nine and the six that meet at the turn, and 96 is its
own turn. 96 lacks 4 of the whole and the turned word lacks 33 of it: what stands above, and what stands below. the whole is
three of what stands below and a unit -/
theorem the_whole :
    number [.g2, .g9] + number (turn numerals [.g2, .g9]) = number (strung numerals [.g9]) ∧
    written (number [.g2, .g9] + number (turn numerals [.g2, .g9])) = strung numerals [.g9] ∧
    turn numerals (strung numerals [.g9]) = strung numerals [.g9] ∧
    4 + number (strung numerals [.g9]) = whole ∧ 33 + number (turn numerals [.g2, .g9]) = whole ∧
    whole = 33 + 33 + 1 + 33 := by decide

/-- theorem r11 (c), above and below. whatever the word, what stands above and the word come to what stands below: above is what the word and its turn lack of
the whole, and below is what the turn lacks of it -/
theorem down_by_the_word (w v : Nat) (h : w + v ≤ whole) : (whole - (w + v)) + w = whole - v := by
  unfold whole at *; omega

/-- theorem r11 (d), only one. of the thirty-six words of two glyphs that turn into words of two glyphs, 29 and its turn are
the only ones whose sum with the turn is its own turn -/
theorem only_sum : ∀ x ∈ turners, ∀ y ∈ turners,
    turn numerals (written (number [x, y] + number (turn numerals [x, y]))) = written (number [x, y] + number (turn numerals [x, y])) →
    (x = .g2 ∧ y = .g9) ∨ (x = .g6 ∧ y = .g7) := by decide

/-- 29 is the only one whose sum with its turn is the glyph at its turn followed by that glyph turned -/
theorem only_meeting : ∀ x ∈ turners, ∀ y ∈ turners,
    number [x, y] + number (turn numerals [x, y]) = number (strung numerals [y]) → x = .g2 ∧ y = .g9 := by decide

/-- and 29 is the only one whose figure leaves a unit: the turned word less the word, less what stands below, less what stands
above -/
theorem only_unit : ∀ x ∈ turners, ∀ y ∈ turners, number [x, y] + number (turn numerals [x, y]) ≤ whole →
    number (turn numerals [x, y]) = number [x, y] + (whole - number (turn numerals [x, y])) + (whole - (number [x, y] + number (turn numerals [x, y]))) + 1 →
    x = .g2 ∧ y = .g9 := by decide

/-! the twelve, and the two mirrors -/

/-- the semitones of an octave -/
def semitones : Nat := 12

/-- the mirror across: the word read backwards -/
def across {A : Type} (w : List A) : List A := w.reverse

/-- the mirror down: every glyph turned where it stands -/
def down {A : Type} (T : Turned A) (w : List A) : List A := w.map T.t

/-- theorem r11 (b), the two mirrors. the turn is both mirrors, taken in either order, and each mirror is its own way back -/
theorem two_mirrors {A : Type} (T : Turned A) (w : List A) :
    turn T w = across (down T w) ∧ turn T w = down T (across w) ∧ across (across w) = w ∧ down T (down T w) = w := by
  refine ⟨rfl, ?_, ?_, ?_⟩
  · show (w.map T.t).reverse = (w.reverse).map T.t
    rw [List.map_reverse]
  · simp [across]
  · show (w.map T.t).map T.t = w
    rw [List.map_map, show (T.t ∘ T.t) = id from funext T.tt, List.map_id]

/-- theorem r11 (a), harmonia. counted by twelves the word is two octaves and a fourth, and its turn five octaves and a fifth:
together eight octaves, and a fourth and a fifth are an octave. above stands a major third and below two octaves and a major
sixth, the third and the fourth together, and the whole is the eight octaves and that third. a fifth less a tone is a fourth,
and a fourth less a major third is a semitone -/
theorem harmonia :
    number [.g2, .g9] = 2 * semitones + 5 ∧ number (turn numerals [.g2, .g9]) = 5 * semitones + 7 ∧ 5 + 7 = semitones ∧
    number [.g2, .g9] + number (turn numerals [.g2, .g9]) = 8 * semitones ∧
    4 + 5 = 9 ∧ 33 = 2 * semitones + 9 ∧ whole = 8 * semitones + 4 ∧
    62 = 5 * semitones + 2 ∧ 7 - 2 = 5 ∧ 5 - 4 = 1 := by decide

/-- theorem r11 (b), for the figure. across alone the word reads 92 and down alone 76, a minor sixth and a major third, and
they come to fourteen octaves. the three forms that are not the word stand apart by the squares of four, three and five. three,
four and five are the semitones of the minor third, the major third and the fourth, and they fill the octave -/
theorem the_mirrors :
    number (across [.g2, .g9]) = 92 ∧ number (down numerals [.g2, .g9]) = 76 ∧
    92 = 7 * semitones + 8 ∧ 76 = 6 * semitones + 4 ∧ 8 + 4 = semitones ∧ 92 + 76 = 14 * semitones ∧
    92 - 76 = 4 ^ 2 ∧ 76 - 67 = 3 ^ 2 ∧ 92 - 67 = 5 ^ 2 ∧ 3 ^ 2 + 4 ^ 2 = 5 ^ 2 ∧ 3 + 4 + 5 = semitones := by decide

/-- theorem r11 (d): 29 is the only word of two glyphs that is a fourth with a fifth for its turn -/
theorem only_fourth : ∀ x ∈ turners, ∀ y ∈ turners,
    number [x, y] % semitones = 5 → number (turn numerals [x, y]) % semitones = 7 → x = .g2 ∧ y = .g9 := by decide

/-- and the only one whose three other forms stand apart by those squares -/
theorem only_squares : ∀ x ∈ turners, ∀ y ∈ turners,
    number (across [x, y]) = number (down numerals [x, y]) + 4 ^ 2 →
    number (down numerals [x, y]) = number (turn numerals [x, y]) + 3 ^ 2 → x = .g2 ∧ y = .g9 := by decide

end lyre

/-- one bit, laid by exclusive or -/
def bit : Mix Bool := ⟨false, xor, fun a => by cases a <;> rfl, fun v a => by cases v <;> cases a <;> rfl⟩

end Revertere

open Revertere in
#print axioms run_inv
open Revertere in
#print axioms returns
open Revertere in
#print axioms forth
open Revertere in
#print axioms adjunction
open Revertere in
#print axioms retardation_is_advancement
open Revertere in
#print axioms one_way_through
open Revertere in
#print axioms lent_comes_back
open Revertere in
#print axioms harmony
open Revertere in
#print axioms octave
open Revertere in
#print axioms octave_back
open Revertere in
#print axioms the_bow
open Revertere in
#print axioms bow_length
open Revertere in
#print axioms strung_agrees
open Revertere in
#print axioms strung_read
open Revertere in
#print axioms strung_one_word
open Revertere in
#print axioms even_self_turned
open Revertere in
#print axioms the_row
open Revertere in
#print axioms one
open Revertere in
#print axioms self_turned_undoes_itself
open Revertere in
#print axioms self_turned_even_is_one
open Revertere in
#print axioms moved_keeps
open Revertere in
#print axioms figure_lawful
open Revertere in
#print axioms figure_down
open Revertere in
#print axioms figure_up
open Revertere in
#print axioms figure_stops
open Revertere in
#print axioms a_unit_is_left
open Revertere in
#print axioms inv_run
open Revertere in
#print axioms run_comm
open Revertere in
#print axioms fixed_law_returns
open Revertere in
#print axioms trace_kept
open Revertere in
#print axioms together
open Revertere in
#print axioms lawful_moved
open Revertere in
#print axioms palindrome
open Revertere in
#print axioms braid_computes
open Revertere in
#print axioms contract_kept
open Revertere in
#print axioms the_whole
open Revertere in
#print axioms down_by_the_word
open Revertere in
#print axioms only_sum
open Revertere in
#print axioms only_meeting
open Revertere in
#print axioms only_unit
open Revertere in
#print axioms two_mirrors
open Revertere in
#print axioms harmonia
open Revertere in
#print axioms the_mirrors
open Revertere in
#print axioms only_fourth
open Revertere in
#print axioms only_squares
