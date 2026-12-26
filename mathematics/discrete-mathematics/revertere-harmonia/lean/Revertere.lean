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

/-! ## §12. The boundary and the load (Theorems R12 and R13)

Nested binary coordinates on width `n`, finite classical reversible circuits lifted
into nested quantum programs via `S U J`, fixed-boundary erasure equivalence `InFBE B`,
and the independent dynamic-load column (bounded multiplicity, depth-2 bipartite CZ
exponential subtree / Schmidt rank, and constructive oracle query separation).
All proofs use core Lean 4.35.0 on propext and Quot.sound alone. -/

namespace Revertere

/-- Binary address of width `n`. -/
def qAddr : Nat → Type
  | 0 => Unit
  | n + 1 => Bool × qAddr n

/-- Nested binary tree of depth `n` over value type `A`. -/
def qNested (A : Type) : Nat → Type
  | 0 => A
  | n + 1 => qNested A n × qNested A n

def qSplit {A : Type} : (n : Nat) → (qAddr n → A) → qNested A n
  | 0, f => f ()
  | n + 1, f => (qSplit n (fun x => f (false, x)), qSplit n (fun x => f (true, x)))

def qJoin {A : Type} : (n : Nat) → qNested A n → (qAddr n → A)
  | 0, t => fun _ => t
  | n + 1, t => fun x => if x.1 then qJoin n t.2 x.2 else qJoin n t.1 x.2

theorem qJoin_split {A : Type} (n : Nat) (f : qAddr n → A) : qJoin n (qSplit n f) = f := by
  induction n with
  | zero => funext x; cases x; rfl
  | succ n ih =>
    funext x
    change Bool × qAddr n at x
    obtain ⟨b, x⟩ := x
    cases b <;> simp [qJoin, qSplit, ih]

theorem qSplit_join {A : Type} (n : Nat) (t : qNested A n) : qSplit n (qJoin n t) = t := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change qNested A n × qNested A n at t
    obtain ⟨l, r⟩ := t
    simp [qSplit, qJoin, ih]
    rfl

def qGate {A : Type} (n : Nat) (g : (qAddr n → A) → (qAddr n → A)) (t : qNested A n) : qNested A n :=
  qSplit n (g (qJoin n t))

theorem qGate_evolve {A : Type} (n : Nat) (g : (qAddr n → A) → (qAddr n → A)) (t : qNested A n) :
    qJoin n (qGate n g t) = g (qJoin n t) := qJoin_split n _

theorem qGate_rewind {A : Type} (n : Nat) (g inv : (qAddr n → A) → (qAddr n → A))
    (h : ∀ f, inv (g f) = f) (t : qNested A n) : qGate n inv (qGate n g t) = t := by
  unfold qGate
  rw [qJoin_split, h, qSplit_join]

def qAddrDecEq : (m : Nat) → DecidableEq (qAddr m)
  | 0 => fun () () => isTrue rfl
  | m + 1 =>
    letI : DecidableEq (qAddr m) := qAddrDecEq m
    fun (a₁, x₁) (a₂, x₂) =>
      match decEq a₁ a₂, decEq x₁ x₂ with
      | isTrue ha, isTrue hx => isTrue (by cases ha; cases hx; rfl)
      | isFalse ha, _ => isFalse (fun h => ha (congrArg Prod.fst h))
      | _, isFalse hx => isFalse (fun h => hx (congrArg Prod.snd h))

instance instDecidableEqQAddr (m : Nat) : DecidableEq (qAddr m) := qAddrDecEq m

/-- Reversible classical permutation gate on width `n`. -/
structure ClPerm (n : Nat) where
  fwd : qAddr n → qAddr n
  rev : qAddr n → qAddr n
  left_inv : ∀ x, rev (fwd x) = x
  right_inv : ∀ x, fwd (rev x) = x

abbrev ClProgram (n : Nat) := List (ClPerm n)

def clRunAddr {n : Nat} (p : ClProgram n) (x : qAddr n) : qAddr n :=
  p.foldl (fun a g => g.fwd a) x

/-- Reversible quantum amplitude operator on width `n`. -/
structure QOp (A : Type) (n : Nat) where
  forward : (qAddr n → A) → (qAddr n → A)
  inverse : (qAddr n → A) → (qAddr n → A)
  left_inv : ∀ s, inverse (forward s) = s
  right_inv : ∀ s, forward (inverse s) = s

abbrev QProgram (A : Type) (n : Nat) := List (QOp A n)

def QOp.swap {A : Type} {n : Nat} (g : QOp A n) : QOp A n :=
  ⟨g.inverse, g.forward, g.right_inv, g.left_inv⟩

def qAdjoint {A : Type} {n : Nat} (p : QProgram A n) : QProgram A n :=
  p.reverse.map QOp.swap

def qFlat {A : Type} {n : Nat} (p : QProgram A n) (s : qAddr n → A) : qAddr n → A :=
  p.foldl (fun x g => g.forward x) s

def qRun {A : Type} {n : Nat} (p : QProgram A n) (t : qNested A n) : qNested A n :=
  p.foldl (fun x g => qGate n g.forward x) t

def liftPerm (A : Type) {n : Nat} (g : ClPerm n) : QOp A n where
  forward s := fun x => s (g.rev x)
  inverse s := fun x => s (g.fwd x)
  left_inv s := by funext x; simp [g.left_inv]
  right_inv s := by funext x; simp [g.right_inv]

def liftClProgram (A : Type) {n : Nat} (p : ClProgram n) : QProgram A n :=
  p.map (liftPerm A)

theorem qFlat_append {A : Type} {n : Nat} (p q : QProgram A n) (s : qAddr n → A) :
    qFlat (p ++ q) s = qFlat q (qFlat p s) := by
  unfold qFlat; rw [List.foldl_append]

theorem qAdjoint_append {A : Type} {n : Nat} (p q : QProgram A n) :
    qAdjoint (p ++ q) = qAdjoint q ++ qAdjoint p := by
  unfold qAdjoint; rw [List.reverse_append, List.map_append]

theorem qAdjoint_cons {A : Type} {n : Nat} (g : QOp A n) (p : QProgram A n) :
    qAdjoint (g :: p) = qAdjoint p ++ [g.swap] :=
  qAdjoint_append [g] p

theorem qRead_run {A : Type} {n : Nat} (p : QProgram A n) (t : qNested A n) :
    qJoin n (qRun p t) = qFlat p (qJoin n t) := by
  induction p generalizing t with
  | nil => rfl
  | cons g p ih =>
    change qJoin n (qRun p (qGate n g.forward t)) = qFlat p (g.forward (qJoin n t))
    rw [ih, qGate_evolve]

theorem qRun_eq_gate {A : Type} {n : Nat} (p : QProgram A n) (t : qNested A n) :
    qRun p t = qGate n (qFlat p) t := by
  unfold qGate; rw [← qRead_run, qSplit_join]

theorem qFlat_rewind {A : Type} {n : Nat} (p : QProgram A n) (s : qAddr n → A) :
    qFlat (qAdjoint p) (qFlat p s) = s := by
  induction p generalizing s with
  | nil => rfl
  | cons g p ih =>
    rw [qAdjoint_cons, qFlat_append]
    change g.inverse (qFlat (qAdjoint p) (qFlat p (g.forward s))) = s
    rw [ih, g.left_inv]

theorem qRun_rewind {A : Type} {n : Nat} (p : QProgram A n) (t : qNested A n) :
    qRun (qAdjoint p) (qRun p t) = t := by
  rw [qRun_eq_gate, qRun_eq_gate]
  exact qGate_rewind n (qFlat p) (qFlat (qAdjoint p)) (qFlat_rewind p) t

theorem liftClProgram_eval (A : Type) {n : Nat} (p : ClProgram n) (s : qAddr n → A) (x : qAddr n) :
    qJoin n (qRun (liftClProgram A p) (qSplit n s)) (clRunAddr p x) = s x := by
  induction p generalizing s x with
  | nil =>
    change qJoin n (qSplit n s) x = s x
    rw [qJoin_split]
  | cons g p ih =>
    have hstep : liftClProgram A (g :: p) = liftPerm A g :: liftClProgram A p := rfl
    rw [hstep]
    change qJoin n (qRun (liftClProgram A p) (qGate n (liftPerm A g).forward (qSplit n s)))
           (clRunAddr p (g.fwd x)) = s x
    have hgate : qGate n (liftPerm A g).forward (qSplit n s) = qSplit n (fun y => s (g.rev y)) := by
      unfold qGate; rw [qJoin_split]; rfl
    rw [hgate, ih (fun y => s (g.rev y)) (g.fwd x), g.left_inv]

structure ErasureAccount where
  interiorBits : Nat
  boundaryBits : Nat
  deriving DecidableEq

def boundaryExecute {A Out : Type} {n : Nat} (B : Nat)
    (p : QProgram A n) (readout : qNested A n → Out) (t : qNested A n) :
    qNested A n × Out × ErasureAccount :=
  let mid := qRun p t
  let ans := readout mid
  let restored := qRun (qAdjoint p) mid
  (restored, ans, ⟨0, B⟩)

def InFBE {A Out : Type} {n : Nat} (B : Nat)
    (exec : qNested A n → qNested A n × Out × ErasureAccount) : Prop :=
  ∀ t : qNested A n, (exec t).1 = t ∧ (exec t).2.2 = ⟨0, B⟩

theorem quantum_in_FBE {A Out : Type} {n : Nat} (B : Nat)
    (p : QProgram A n) (readout : qNested A n → Out) :
    InFBE B (boundaryExecute B p readout) := by
  intro t; exact ⟨qRun_rewind p t, rfl⟩

theorem classical_in_FBE {A Out : Type} {n : Nat} (B : Nat)
    (p : ClProgram n) (readout : qNested A n → Out) :
    InFBE B (boundaryExecute B (liftClProgram A p) readout) :=
  quantum_in_FBE B (liftClProgram A p) readout

/-- Theorem R12 (Fixed-boundary erasure equivalence). -/
theorem fixed_boundary_erasure_equivalence {A Out₁ Out₂ : Type} {n₁ n₂ : Nat} (B : Nat)
    (cp : ClProgram n₁) (r₁ : qNested A n₁ → Out₁)
    (qp : QProgram A n₂) (r₂ : qNested A n₂ → Out₂) :
    InFBE B (boundaryExecute B (liftClProgram A cp) r₁) ∧
    InFBE B (boundaryExecute B qp r₂) ∧
    (∀ t₁ t₂, (boundaryExecute B (liftClProgram A cp) r₁ t₁).2.2 =
              (boundaryExecute B qp r₂ t₂).2.2) :=
  ⟨classical_in_FBE B cp r₁, quantum_in_FBE B qp r₂, fun _ _ => rfl⟩

def stepWork (levelCounts : List Nat) : Nat := levelCounts.foldl (· + ·) 0

def totalWork (trace : List (List Nat)) : Nat :=
  (trace.map stepWork).foldl (· + ·) 0

private theorem foldl_nat_init (xs : List Nat) (init : Nat) :
    xs.foldl (· + ·) init = init + xs.foldl (· + ·) 0 := by
  induction xs generalizing init with
  | nil => simp
  | cons x ys ih =>
    simp only [List.foldl_cons, Nat.zero_add]
    rw [ih (init + x), ih x]; omega

theorem stepWork_le (counts : List Nat) (R : Nat) (hb : ∀ c ∈ counts, c ≤ R) :
    stepWork counts ≤ counts.length * R := by
  unfold stepWork
  induction counts with
  | nil => simp
  | cons a t ih =>
    have ha : a ≤ R := hb a List.mem_cons_self
    have ht : ∀ c ∈ t, c ≤ R := fun c hc => hb c (List.mem_cons_of_mem a hc)
    simp only [List.foldl_cons, Nat.zero_add, List.length_cons]
    rw [foldl_nat_init t a]
    have hrec := ih ht
    rw [Nat.succ_mul]; omega

/-- Theorem R13(a): bounded subtree multiplicity yields work at most `T * (n * R)`. -/
theorem totalWork_le (trace : List (List Nat)) (n R : Nat)
    (hlen : ∀ row ∈ trace, row.length = n)
    (hb : ∀ row ∈ trace, ∀ c ∈ row, c ≤ R) :
    totalWork trace ≤ trace.length * (n * R) := by
  unfold totalWork
  induction trace with
  | nil => simp
  | cons row rest ih =>
    have hrow_len : row.length = n := hlen row List.mem_cons_self
    have hrow_b : ∀ c ∈ row, c ≤ R := hb row List.mem_cons_self
    have hstep : stepWork row ≤ n * R := hrow_len ▸ stepWork_le row R hrow_b
    have hrest := ih (fun r hr => hlen r (List.mem_cons_of_mem row hr))
                     (fun r hr => hb r (List.mem_cons_of_mem row hr))
    simp only [List.map_cons, List.foldl_cons, Nat.zero_add, List.length_cons]
    rw [foldl_nat_init (rest.map stepWork) (stepWork row), Nat.succ_mul]; omega

def dotBool : (m : Nat) → qAddr m → qAddr m → Bool
  | 0, (), () => false
  | m + 1, (a, xs), (b, ys) => Bool.xor (a && b) (dotBool m xs ys)

def dotSign (m : Nat) (x y : qAddr m) : Int :=
  if dotBool m x y then -1 else 1

def allQAddrs : (m : Nat) → List (qAddr m)
  | 0 => [()]
  | m + 1 =>
    (allQAddrs m).map (fun x => (false, x)) ++
    (allQAddrs m).map (fun x => (true, x))

theorem allQAddrs_length (m : Nat) : (allQAddrs m).length = 2 ^ m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change ((allQAddrs m).map (fun x : qAddr m => (false, x)) ++
            (allQAddrs m).map (fun x : qAddr m => (true, x))).length = 2 ^ (m + 1)
    rw [List.length_append, List.length_map, List.length_map, ih, Nat.pow_succ, Nat.mul_two]

private theorem qNodup_map_inj {α β : Type} (f : α → β) (hf : ∀ a₁ a₂, f a₁ = f a₂ → a₁ = a₂) :
    ∀ {xs : List α}, xs.Nodup → (xs.map f).Nodup
  | [], _ => List.Pairwise.nil
  | x :: xs, h => by
    rw [List.map_cons, List.nodup_cons]
    obtain ⟨hx, hxs⟩ := List.nodup_cons.mp h
    refine ⟨?_, qNodup_map_inj f hf hxs⟩
    intro hmem
    obtain ⟨y, hy, heq⟩ := List.mem_map.mp hmem
    exact hx (hf y x heq ▸ hy)

theorem allQAddrs_nodup (m : Nat) : (allQAddrs m).Nodup := by
  induction m with
  | zero =>
    change [()].Nodup
    rw [List.nodup_cons]
    exact ⟨by simp, List.Pairwise.nil⟩
  | succ m ih =>
    change ((allQAddrs m).map (fun x : qAddr m => (false, x)) ++
            (allQAddrs m).map (fun x : qAddr m => (true, x))).Nodup
    rw [List.nodup_append]
    refine ⟨qNodup_map_inj (fun x => (false, x)) (fun _ _ h => by cases h; rfl) ih,
            qNodup_map_inj (fun x => (true, x)) (fun _ _ h => by cases h; rfl) ih, ?_⟩
    intro a ha b hb
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp ha
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hb
    intro h; cases h

def zeroQAddr : (m : Nat) → qAddr m
  | 0 => ()
  | m + 1 => (false, zeroQAddr m)

private theorem dotBool_zeroQAddr (k : Nat) (u : qAddr k) :
    dotBool k u (zeroQAddr k) = false := by
  induction k with
  | zero => cases u; rfl
  | succ k ih => obtain ⟨c, us⟩ := u; simp [dotBool, zeroQAddr, ih us]

theorem exists_separating_probe :
    ∀ (m : Nat) (x₁ x₂ : qAddr m), x₁ ≠ x₂ →
      ∃ e : qAddr m, dotBool m x₁ e ≠ dotBool m x₂ e
  | 0, (), (), h => absurd rfl h
  | m + 1, (b₁, xs₁), (b₂, xs₂), h => by
    by_cases hb : b₁ = b₂
    · subst hb
      have hxs : xs₁ ≠ xs₂ := fun heq => h (congrArg (fun z => (b₁, z)) heq)
      obtain ⟨e, he⟩ := exists_separating_probe m xs₁ xs₂ hxs
      refine ⟨(false, e), ?_⟩
      simpa [dotBool] using he
    · refine ⟨(true, zeroQAddr m), ?_⟩
      simp only [dotBool, dotBool_zeroQAddr m xs₁, dotBool_zeroQAddr m xs₂, Bool.and_true, Bool.xor_false]
      exact hb

/-- Theorem R13(b): depth-2 bipartite CZ produces `2^m` pairwise distinct right subtrees. -/
theorem bipartite_cz_subtrees_distinct (m : Nat) (x₁ x₂ : qAddr m)
    (h : qSplit m (dotSign m x₁) = qSplit m (dotSign m x₂)) : x₁ = x₂ := by
  by_cases heq : x₁ = x₂
  · exact heq
  · exfalso
    have hfun : dotSign m x₁ = dotSign m x₂ := by
      have hj := congrArg (qJoin m) h
      rwa [qJoin_split, qJoin_split] at hj
    obtain ⟨e, he⟩ := exists_separating_probe m x₁ x₂ heq
    have hval := congrFun hfun e
    unfold dotSign at hval
    cases h1 : dotBool m x₁ e <;> cases h2 : dotBool m x₂ e
    · exact he (h1.trans h2.symm)
    · simp [h1, h2] at hval
    · simp [h1, h2] at hval
    · exact he (h1.trans h2.symm)

def bipartiteSubtrees (m : Nat) : List (qNested Int m) :=
  (allQAddrs m).map (fun x => qSplit m (dotSign m x))

theorem bipartite_cz_distinct_count (m : Nat) :
    (bipartiteSubtrees m).Nodup ∧ (bipartiteSubtrees m).length = 2 ^ m := by
  constructor
  · exact qNodup_map_inj (fun x => qSplit m (dotSign m x))
      (fun x₁ x₂ h => bipartite_cz_subtrees_distinct m x₁ x₂ h) (allQAddrs_nodup m)
  · unfold bipartiteSubtrees; rw [List.length_map, allQAddrs_length]

def innerProd (m : Nat) (f g : qAddr m → Int) : Int :=
  ((allQAddrs m).map (fun y => f y * g y)).foldl (· + ·) 0

private theorem qFoldl_add_init (xs : List Int) (init : Int) :
    xs.foldl (· + ·) init = init + xs.foldl (· + ·) 0 := by
  induction xs generalizing init with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons, Int.zero_add]
    rw [ih (init + a), ih a]; omega

private theorem qFoldl_add_append (xs ys : List Int) :
    (xs ++ ys).foldl (· + ·) 0 = xs.foldl (· + ·) 0 + ys.foldl (· + ·) 0 := by
  rw [List.foldl_append, qFoldl_add_init]

private theorem qFoldl_add_map_neg (xs : List Int) :
    (xs.map (fun z => -z)).foldl (· + ·) 0 = -(xs.foldl (· + ·) 0) := by
  induction xs with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.foldl_cons, Int.zero_add]
    rw [qFoldl_add_init (t.map (fun z => -z)) (-a), qFoldl_add_init t a, ih]; omega

private theorem dotSign_step (m : Nat) (a b : Bool) (x y : qAddr m) :
    dotSign (m + 1) (a, x) (b, y) = (if a && b then (-1 : Int) else 1) * dotSign m x y := by
  unfold dotSign
  change (if Bool.xor (a && b) (dotBool m x y) then (-1 : Int) else 1) =
         (if a && b then (-1 : Int) else 1) * (if dotBool m x y then (-1 : Int) else 1)
  cases a <;> cases b <;> cases dotBool m x y <;> rfl

private theorem innerProd_succ (m : Nat) (f g : qAddr (m + 1) → Int) :
    innerProd (m + 1) f g =
      innerProd m (fun y => f (false, y)) (fun y => g (false, y)) +
      innerProd m (fun y => f (true, y)) (fun y => g (true, y)) := by
  unfold innerProd
  have h1 :
      (allQAddrs (m + 1)).map (fun y => f y * g y) =
      ((allQAddrs m).map (fun y => f (false, y) * g (false, y))) ++
      ((allQAddrs m).map (fun y => f (true, y) * g (true, y))) := by
    let pF : qAddr m → qAddr (m + 1) := fun y => (false, y)
    let pT : qAddr m → qAddr (m + 1) := fun y => (true, y)
    change (((allQAddrs m).map pF) ++ ((allQAddrs m).map pT)).map (fun y => f y * g y) = _
    rw [List.map_append, List.map_map, List.map_map]; rfl
  rw [h1, qFoldl_add_append]

private theorem innerProd_neg (m : Nat) (f g : qAddr m → Int) :
    innerProd m (fun y => -f y) g = -innerProd m f g := by
  unfold innerProd
  have h : (allQAddrs m).map (fun y => (-f y) * g y) =
      ((allQAddrs m).map (fun y => f y * g y)).map (fun z => -z) := by
    rw [List.map_map]; apply List.map_congr_left; intro y _; exact Int.neg_mul (f y) (g y)
  rw [h, qFoldl_add_map_neg]

private theorem innerProd_congr {m : Nat} {f₁ f₂ g₁ g₂ : qAddr m → Int}
    (hf : ∀ y, f₁ y = f₂ y) (hg : ∀ y, g₁ y = g₂ y) :
    innerProd m f₁ g₁ = innerProd m f₂ g₂ := by
  unfold innerProd; congr 1; apply List.map_congr_left; intro y _; rw [hf y, hg y]

theorem bipartite_cz_orthogonal (m : Nat) (x₁ x₂ : qAddr m) :
    innerProd m (dotSign m x₁) (dotSign m x₂) = if x₁ = x₂ then (2 ^ m : Nat) else 0 := by
  induction m with
  | zero => cases x₁; cases x₂; rfl
  | succ m ih =>
    obtain ⟨a₁, u₁⟩ := x₁
    obtain ⟨a₂, u₂⟩ := x₂
    rw [innerProd_succ]
    have hF : innerProd m (fun y => dotSign (m + 1) (a₁, u₁) (false, y))
                          (fun y => dotSign (m + 1) (a₂, u₂) (false, y)) =
              innerProd m (dotSign m u₁) (dotSign m u₂) :=
      innerProd_congr (fun y => by simp [dotSign_step]) (fun y => by simp [dotSign_step])
    rw [hF]
    by_cases ha : a₁ = a₂
    · subst ha
      have hT : innerProd m (fun y => dotSign (m + 1) (a₁, u₁) (true, y))
                            (fun y => dotSign (m + 1) (a₁, u₂) (true, y)) =
                innerProd m (dotSign m u₁) (dotSign m u₂) := by
        cases a₁
        · exact innerProd_congr (fun y => by simp [dotSign_step]) (fun y => by simp [dotSign_step])
        · have h1 := innerProd_congr
            (f₁ := fun y => dotSign (m + 1) (true, u₁) (true, y))
            (f₂ := fun y => -dotSign m u₁ y)
            (g₁ := fun y => dotSign (m + 1) (true, u₂) (true, y))
            (g₂ := fun y => -dotSign m u₂ y)
            (fun y => by simp [dotSign_step]) (fun y => by simp [dotSign_step])
          rw [h1]; unfold innerProd; congr 1; apply List.map_congr_left
          intro y _; exact Int.neg_mul_neg (dotSign m u₁ y) (dotSign m u₂ y)
      rw [hT, ih u₁ u₂]
      by_cases hu : u₁ = u₂
      · subst hu
        rw [ite_eq_left rfl]
        split
        · simp [Nat.pow_succ, Nat.mul_two]
        · next hne => exact absurd rfl hne
      · rw [ite_eq_right hu]
        split
        · next heq => exact absurd (congrArg Prod.snd heq) hu
        · rfl
    · have hT : innerProd m (fun y => dotSign (m + 1) (a₁, u₁) (true, y))
                            (fun y => dotSign (m + 1) (a₂, u₂) (true, y)) =
                -innerProd m (dotSign m u₁) (dotSign m u₂) := by
        cases a₁ <;> cases a₂
        · exact absurd rfl ha
        · have h1 := innerProd_congr
            (f₁ := fun y => dotSign (m + 1) (false, u₁) (true, y))
            (f₂ := dotSign m u₁)
            (g₁ := fun y => dotSign (m + 1) (true, u₂) (true, y))
            (g₂ := fun y => -dotSign m u₂ y)
            (fun y => by simp [dotSign_step]) (fun y => by simp [dotSign_step])
          rw [h1]
          have h2 : innerProd m (dotSign m u₁) (fun y => -dotSign m u₂ y) =
                    innerProd m (fun y => -dotSign m u₁ y) (dotSign m u₂) := by
            unfold innerProd; congr 1; apply List.map_congr_left
            intro y _; rw [Int.mul_neg, Int.neg_mul]
          rw [h2, innerProd_neg]
        · have h1 := innerProd_congr
            (f₁ := fun y => dotSign (m + 1) (true, u₁) (true, y))
            (f₂ := fun y => -dotSign m u₁ y)
            (g₁ := fun y => dotSign (m + 1) (false, u₂) (true, y))
            (g₂ := dotSign m u₂)
            (fun y => by simp [dotSign_step]) (fun y => by simp [dotSign_step])
          rw [h1, innerProd_neg]
        · exact absurd rfl ha
      rw [hT, Int.add_right_neg]
      split
      · next heq => exact absurd (congrArg Prod.fst heq) ha
      · rfl

/-- Theorem R13(c): single Walsh-Hadamard query vs deterministic decision-tree lower bound. -/
theorem bv_single_query_exact (m : Nat) (s t : qAddr m) :
    innerProd m (dotSign m t) (dotSign m s) = if t = s then (2 ^ m : Nat) else 0 :=
  bipartite_cz_orthogonal m t s

inductive DetTree (m : Nat) where
  | leaf (ans : qAddr m) : DetTree m
  | branch (q : qAddr m) (onFalse onTrue : DetTree m) : DetTree m

def DetTree.depth : DetTree m → Nat
  | .leaf _ => 0
  | .branch _ l r => 1 + max l.depth r.depth

def DetTree.eval (O : qAddr m → Bool) : DetTree m → qAddr m
  | .leaf ans => ans
  | .branch q l r => if O q then r.eval O else l.eval O

def DetTree.outputs : DetTree m → List (qAddr m)
  | .leaf ans => [ans]
  | .branch _ l r => l.outputs ++ r.outputs

theorem DetTree.eval_mem_outputs (T : DetTree m) (O : qAddr m → Bool) :
    T.eval O ∈ T.outputs := by
  induction T with
  | leaf ans => simp [DetTree.eval, DetTree.outputs]
  | branch q l r ihl ihr =>
    unfold DetTree.eval DetTree.outputs
    split <;> simp [ihl, ihr]

theorem DetTree.outputs_length_le (T : DetTree m) :
    T.outputs.length ≤ 2 ^ T.depth := by
  induction T with
  | leaf ans => simp [DetTree.outputs, DetTree.depth]
  | branch q l r ihl ihr =>
    simp only [DetTree.outputs, DetTree.depth, List.length_append, Nat.pow_add, Nat.pow_one]
    have h1 : 2 ^ l.depth ≤ 2 ^ max l.depth r.depth :=
      Nat.pow_le_pow_right (by omega) (Nat.le_max_left _ _)
    have h2 : 2 ^ r.depth ≤ 2 ^ max l.depth r.depth :=
      Nat.pow_le_pow_right (by omega) (Nat.le_max_right _ _)
    omega

private def qMemDec {α : Type} [DecidableEq α] (a : α) : (ys : List α) → Decidable (a ∈ ys)
  | [] => isFalse (by simp)
  | y :: ys =>
    match decEq a y with
    | isTrue h => isTrue (h ▸ List.mem_cons_self)
    | isFalse hne =>
      match qMemDec a ys with
      | isTrue hm => isTrue (List.mem_cons_of_mem y hm)
      | isFalse hnm => isFalse (fun h => by
          cases List.mem_cons.mp h with
          | inl eq => exact hne eq
          | inr mem => exact hnm mem)

private def qRemoveOne {α : Type} [DecidableEq α] (a : α) : List α → List α
  | [] => []
  | y :: ys => if a = y then ys else y :: qRemoveOne a ys

private theorem qRemoveOne_length_of_mem {α : Type} [DecidableEq α] (a : α) :
    ∀ {ys : List α}, a ∈ ys → (qRemoveOne a ys).length + 1 = ys.length
  | [], h => by cases h
  | y :: ys, h => by
    unfold qRemoveOne
    split
    · rfl
    · next hne =>
      cases List.mem_cons.mp h with
      | inl heq => exact absurd heq hne
      | inr hmem =>
        simp only [List.length_cons]
        have ih := qRemoveOne_length_of_mem a hmem; omega

private theorem qMem_removeOne_of_ne {α : Type} [DecidableEq α] {a z : α} (hne : z ≠ a) :
    ∀ {ys : List α}, z ∈ ys → z ∈ qRemoveOne a ys
  | [], h => by cases h
  | y :: ys, h => by
    unfold qRemoveOne
    split
    · next heq =>
      cases List.mem_cons.mp h with
      | inl hzy => exact absurd (hzy.trans heq.symm) hne
      | inr hmem => exact hmem
    · cases List.mem_cons.mp h with
      | inl hzy => exact hzy ▸ List.mem_cons_self
      | inr hmem => exact List.mem_cons_of_mem y (qMem_removeOne_of_ne hne hmem)

private theorem qNot_subset_of_nodup_lt {α : Type} [DecidableEq α] :
    ∀ (xs ys : List α), xs.Nodup → ys.length < xs.length → ∃ x ∈ xs, x ∉ ys
  | [], ys, _, h => by simp at h
  | x :: xs, ys, hnd, hlt =>
    match qMemDec x ys with
    | isTrue hmem => by
      have hnd_xs : xs.Nodup := (List.nodup_cons.mp hnd).2
      have hnot_in : x ∉ xs := (List.nodup_cons.mp hnd).1
      have hlen_rem := qRemoveOne_length_of_mem x hmem
      have hlen' : (qRemoveOne x ys).length < xs.length := by
        simp only [List.length_cons] at hlt; omega
      obtain ⟨z, hz_xs, hz_not⟩ := qNot_subset_of_nodup_lt xs (qRemoveOne x ys) hnd_xs hlen'
      refine ⟨z, List.mem_cons_of_mem x hz_xs, ?_⟩
      intro hz_ys
      have hzx : z ≠ x := fun heq => hnot_in (heq ▸ hz_xs)
      exact hz_not (qMem_removeOne_of_ne hzx hz_ys)
    | isFalse hnm => ⟨x, List.mem_cons_self, hnm⟩

private theorem qPow2_pos : ∀ k : Nat, 0 < 2 ^ k
  | 0 => Nat.zero_lt_one
  | k + 1 => by rw [Nat.pow_succ, Nat.mul_two]; have h := qPow2_pos k; omega

private theorem qPow2_lt_pow2 {a b : Nat} (h : a < b) : 2 ^ a < 2 ^ b := by
  induction b with
  | zero => omega
  | succ b ih =>
    rw [Nat.pow_succ, Nat.mul_two]
    have hp := qPow2_pos b
    match Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with
    | Or.inl hlt => have hrec := ih hlt; omega
    | Or.inr heq => cases heq; omega

theorem bv_classical_query_lower_bound (m : Nat) (T : DetTree m) (hd : T.depth < m) :
    ∃ s : qAddr m, T.eval (dotBool m s) ≠ s := by
  have hpow : 2 ^ T.depth < 2 ^ m := qPow2_lt_pow2 hd
  have hlt : T.outputs.length < (allQAddrs m).length := by
    rw [allQAddrs_length]
    exact Nat.lt_of_le_of_lt T.outputs_length_le hpow
  obtain ⟨s, _, hs_not⟩ := qNot_subset_of_nodup_lt (allQAddrs m) T.outputs (allQAddrs_nodup m) hlt
  refine ⟨s, ?_⟩
  intro heq
  exact hs_not (heq ▸ T.eval_mem_outputs (dotBool m s))

end Revertere

open Revertere in
#print axioms liftClProgram_eval
open Revertere in
#print axioms qRun_rewind
open Revertere in
#print axioms classical_in_FBE
open Revertere in
#print axioms quantum_in_FBE
open Revertere in
#print axioms fixed_boundary_erasure_equivalence
open Revertere in
#print axioms totalWork_le
open Revertere in
#print axioms bipartite_cz_subtrees_distinct
open Revertere in
#print axioms bipartite_cz_distinct_count
open Revertere in
#print axioms bipartite_cz_orthogonal
open Revertere in
#print axioms bv_single_query_exact
open Revertere in
#print axioms bv_classical_query_lower_bound

/-! ## §13. P = FQP and the boundary-flux conservation law (Theorem R14)

Formalizes the native Boundary-Flux Conservation Law over `qAddr n` and `qNested Int n`:
1. Exact polynomial-bound closure (`PolyBound`, `polyMul_eval`, `polyMul_le`).
2. Reversible classical circuit inversion and exact basis-state readout (`clRunAddr_back_fwd`,
   `clRunAddr_fwd_back`, `liftClProgram_basis`).
3. R14(a) compiles the observable with the program. One fixed finite control
   table realizes the answer. Its transition budget depends on the profiles
   computed along the actual round trip. The certificate covers the entire
   question, including input, arithmetic and readout.
4. Phi-Fibonacci-Zeckendorf reversible circulation and exact `glean.sight` orbit injectivity
   (`fib_rung`, `fib_ladder_exact`, `fibStep_inv`, `modRung_fibLifts`, `modexp_fib_ladder`,
   `sight_orbit_injective`).
All proofs use core Lean 4.35.0 on propext and Quot.sound alone. -/

namespace Revertere

/-- Polynomial upper bound `c * (n + 1)^k`. -/
structure PolyBound where
  c : Nat
  k : Nat

def PolyBound.eval (p : PolyBound) (n : Nat) : Nat := p.c * (n + 1) ^ p.k

def polyOne : PolyBound := ⟨1, 0⟩
def polyLinear : PolyBound := ⟨1, 1⟩
def polyMul (p q : PolyBound) : PolyBound := ⟨p.c * q.c, p.k + q.k⟩

theorem polyMul_eval (p q : PolyBound) (n : Nat) :
    (polyMul p q).eval n = p.eval n * q.eval n := by
  unfold polyMul PolyBound.eval
  rw [Nat.pow_add]
  rw [Nat.mul_assoc p.c, Nat.mul_left_comm q.c, ← Nat.mul_assoc p.c]

theorem polyMul_le {a b n : Nat} {p q : PolyBound}
    (ha : a ≤ p.eval n) (hb : b ≤ q.eval n) :
    a * b ≤ (polyMul p q).eval n := by
  rw [polyMul_eval]
  exact Nat.mul_le_mul ha hb

theorem mem_allQAddrs (m : Nat) (x : qAddr m) : x ∈ allQAddrs m := by
  induction m with
  | zero => cases x; exact List.mem_cons_self
  | succ m ih =>
    obtain ⟨b, xs⟩ := x
    change (b, xs) ∈ (allQAddrs m).map (fun y : qAddr m => (false, y)) ++
                     (allQAddrs m).map (fun y : qAddr m => (true, y))
    cases b
    · exact List.mem_append_left _ (List.mem_map.mpr ⟨xs, ih xs, rfl⟩)
    · exact List.mem_append_right _ (List.mem_map.mpr ⟨xs, ih xs, rfl⟩)

def ClPerm.inv {n : Nat} (g : ClPerm n) : ClPerm n :=
  ⟨g.rev, g.fwd, g.right_inv, g.left_inv⟩

def clBack {n : Nat} (p : ClProgram n) : ClProgram n :=
  p.reverse.map ClPerm.inv

theorem clRunAddr_append {n : Nat} (p q : ClProgram n) (x : qAddr n) :
    clRunAddr (p ++ q) x = clRunAddr q (clRunAddr p x) := by
  unfold clRunAddr
  rw [List.foldl_append]

theorem clRunAddr_back_fwd {n : Nat} (p : ClProgram n) (x : qAddr n) :
    clRunAddr (clBack p) (clRunAddr p x) = x := by
  induction p generalizing x with
  | nil => rfl
  | cons g ps ih =>
    unfold clBack
    rw [List.reverse_cons, List.map_append, List.map_cons, List.map_nil, clRunAddr_append]
    change g.rev (clRunAddr (clBack ps) (clRunAddr ps (g.fwd x))) = x
    rw [ih (g.fwd x), g.left_inv]

theorem clRunAddr_fwd_back {n : Nat} (p : ClProgram n) (x : qAddr n) :
    clRunAddr p (clRunAddr (clBack p) x) = x := by
  induction p generalizing x with
  | nil => rfl
  | cons g ps ih =>
    unfold clBack
    rw [List.reverse_cons, List.map_append, List.map_cons, List.map_nil, clRunAddr_append]
    change clRunAddr ps (g.fwd (g.rev (clRunAddr (clBack ps) x))) = x
    rw [g.right_inv, ih x]

/-- Basis state `|x⟩` with amplitude `1` on `x` and `0` elsewhere. -/
def basisState {n : Nat} (x : qAddr n) : qAddr n → Int :=
  fun y => if y = x then 1 else 0

theorem liftClProgram_basis {n : Nat} (p : ClProgram n) (x a : qAddr n) :
    qJoin n (qRun (liftClProgram Int p) (qSplit n (basisState x))) a =
      if a = clRunAddr p x then 1 else 0 := by
  have h1 := liftClProgram_eval Int p (basisState x) (clRunAddr (clBack p) a)
  rw [clRunAddr_fwd_back p a] at h1
  rw [h1]
  unfold basisState
  by_cases ha : a = clRunAddr p x
  · subst ha
    rw [clRunAddr_back_fwd p x, ite_eq_left rfl, ite_eq_left rfl]
  · have hne : clRunAddr (clBack p) a ≠ x := by
      intro heq
      have hf := congrArg (clRunAddr p) heq
      rw [clRunAddr_fwd_back p a] at hf
      exact ha hf
    rw [ite_eq_right hne, ite_eq_right ha]

/-- Decision problem family over nested binary addresses. -/
abbrev DecisionProblem := (n : Nat) → qAddr n → Bool

/-- One finite control table for every input length. Each instruction sees
    just the two stack tops and changes at most one bit of each stack. -/
inductive Move where
  | stay | pop | push (bit : Bool)

def Move.apply (s : List Bool) : Move → List Bool
  | .stay => s
  | .pop => s.tail
  | .push b => b :: s

structure Machine where
  states : Nat
  first : Fin states
  table : Fin states → Option Bool → Option Bool → Bool ⊕ (Fin states × Move × Move)

abbrev Config (M : Machine) := Bool ⊕ (Fin M.states × List Bool × List Bool)

def bits : (n : Nat) → qAddr n → List Bool
  | 0, _ => []
  | n+1, x => x.1 :: bits n x.2

def start (M : Machine) (n : Nat) (x : qAddr n) : Config M :=
  .inr (M.first, bits n x, [])

def tick (M : Machine) : Config M → Config M
  | .inl a => .inl a
  | .inr (i, l, r) =>
    match M.table i l.head? r.head? with
    | .inl a => .inl a
    | .inr (j, u, v) => .inr (j, u.apply l, v.apply r)

def advance (M : Machine) : Nat → Config M → Config M
  | 0, s => s
  | t+1, s => tick M (advance M t s)

theorem advance_more (M : Machine) {s : Config M} {a : Bool} {t u : Nat}
    (h : advance M t s = .inl a) (hu : t ≤ u) : advance M u s = .inl a := by
  induction hu with
  | refl => exact h
  | step _ ih => rw [advance, ih]; rfl

theorem start_ne_halt (M : Machine) (n : Nat) (x : qAddr n) (a : Bool) :
    advance M 0 (start M n x) ≠ .inl a := by simp [advance, start]

structure PolyWorkWitness (L : DecisionProblem) where
  machine : Machine
  clock : PolyBound
  decides : ∀ n x, advance machine (clock.eval n) (start machine n x) = .inl (L n x)

def InPolyWork (L : DecisionProblem) : Prop := Nonempty (PolyWorkWitness L)

/-- Equal residuals share a node. The zero residual has no live descendants. -/
def treeEq : (n : Nat) → DecidableEq (qNested Int n)
  | 0 => inferInstanceAs (DecidableEq Int)
  | n+1 =>
    letI := treeEq n
    inferInstanceAs (DecidableEq (qNested Int n × qNested Int n))

def emptyTree (n : Nat) := qSplit n (fun _ => (0 : Int))

def live (n : Nat) (xs : List (qNested Int n)) : List (qNested Int n) :=
  letI := treeEq n
  (xs.filter fun t => decide (t ≠ emptyTree n)).eraseDups

def profile : (n : Nat) → List (qNested Int n) → List Nat
  | 0, _ => []
  | n+1, xs =>
    let row := live (n+1) xs
    row.length :: profile n (row.flatMap fun t => [t.1, t.2])

theorem profile_width (n : Nat) (xs : List (qNested Int n)) :
    (profile n xs).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [profile, List.length_cons, ih]

def ket {n : Nat} (x : qAddr n) := qSplit n (basisState x)

theorem ket_live {n : Nat} (x : qAddr n) : ket x ≠ emptyTree n := by
  intro h
  have hh := congrArg (fun t => qJoin n t x) h
  simp [ket, emptyTree, qJoin_split, basisState] at hh

theorem live_ket {n : Nat} (x : qAddr n) :
    live n [ket x] = [ket x] ∧ live n [emptyTree n, ket x] = [ket x] ∧
      live n [ket x, emptyTree n] = [ket x] := by
  letI : DecidableEq (qNested Int n) := treeEq n
  have hx : decide (ket x ≠ emptyTree n) = true := decide_eq_true (ket_live x)
  have hz : decide (emptyTree n ≠ emptyTree n) = false :=
    decide_eq_false (fun h => h rfl)
  simp only [live, List.filter_cons, hx, hz, List.filter_nil, ite_true,
    Bool.false_eq_true, ite_false, and_self]
  rfl

theorem basis_child {n : Nat} (b : Bool) (y z : qAddr n) :
    basisState (n := n+1) (b, y) (b, z) = basisState y z := by
  unfold basisState
  by_cases h : z = y
  · subst z; rw [ite_eq_left rfl]; exact ite_eq_left rfl
  · rw [ite_eq_right h]; exact ite_eq_right (fun e => h (congrArg Prod.snd e))

theorem other_child {n : Nat} (b c : Bool) (h : b ≠ c) (y z : qAddr n) :
    basisState (n := n+1) (b, y) (c, z) = 0 := by
  exact ite_eq_right (fun e => h (congrArg Prod.fst e.symm))

theorem ket_profile (n : Nat) (x : qAddr n) (xs : List (qNested Int n))
    (h : live n xs = [ket x]) : profile n xs = List.replicate n 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [profile, h, List.replicate_succ]
    obtain ⟨b, y⟩ := x
    cases b
    · have e : ket (n := n+1) (false, y) = (ket y, emptyTree n) := by
        unfold ket emptyTree
        rw [qSplit]
        apply Prod.ext <;> apply congrArg (qSplit n) <;> funext z
        all_goals first | exact basis_child _ _ _ | exact other_child _ _ (by decide) _ _
      rw [e]
      exact congrArg (List.cons 1) (ih y _ (live_ket y).2.2)
    · have e : ket (n := n+1) (true, y) = (emptyTree n, ket y) := by
        unfold ket emptyTree
        rw [qSplit]
        apply Prod.ext <;> apply congrArg (qSplit n) <;> funext z
        all_goals first | exact basis_child _ _ _ | exact other_child _ _ (by decide) _ _
      rw [e]
      exact congrArg (List.cons 1) (ih y _ (live_ket y).2.1)

/-- Each row is computed from the state actually reached. Include the initial
    state and each return step. There is one row even for an empty program. -/
def rows {n : Nat} : QProgram Int n → qNested Int n → List (List Nat)
  | [], s => [profile n [s]]
  | g :: gs, s => profile n [s] :: rows gs (qGate n g.forward s)

def roundTrip {n : Nat} (p : QProgram Int n) (s : qNested Int n) :=
  rows (p ++ qAdjoint p) s

theorem rows_shape {n : Nat} (p : QProgram Int n) (s : qNested Int n) :
    (rows p s).length = p.length + 1 ∧ ∀ r ∈ rows p s, r.length = n := by
  induction p generalizing s with
  | nil => simp [rows, profile_width]
  | cons g gs ih =>
    have h := ih (qGate n g.forward s)
    simp only [rows, List.length_cons, h.1, List.mem_cons]
    exact ⟨trivial, fun r hr => hr.elim (fun e => e ▸ profile_width n [s]) (h.2 r)⟩

theorem basis_rows {n : Nat} (p : ClProgram n) (x : qAddr n) :
    ∀ r ∈ rows (liftClProgram Int p) (ket x), r = List.replicate n 1 := by
  induction p generalizing x with
  | nil => simp [rows, liftClProgram, ket_profile n x _ (live_ket x).1]
  | cons g gs ih =>
    have step : qGate n (liftPerm Int g).forward (ket x) = ket (g.fwd x) := by
      rw [← qSplit_join n (qGate n _ _)]
      apply congrArg (qSplit n)
      funext a
      exact liftClProgram_basis [g] x a
    change ∀ r ∈ profile n [ket x] :: rows (liftClProgram Int gs)
        (qGate n (liftPerm Int g).forward (ket x)), r = _
    rw [step]
    intro r hr
    rcases List.mem_cons.mp hr with h | h
    · exact h.trans (ket_profile n x _ (live_ket x).1)
    · exact ih _ r h

/-- Pull the question back across one instruction at a time. -/
def compileQuestion {A Out : Type} {n : Nat} :
    QProgram A n → (qNested A n → Out) → qNested A n → Out
  | [], ask => ask
  | g :: gs, ask => compileQuestion gs ask ∘ qGate n g.forward

theorem question_return {A Out : Type} {n : Nat} (B : Nat) (p : QProgram A n)
    (ask : qNested A n → Out) (s : qNested A n) :
    boundaryExecute B p ask s = (s, compileQuestion p ask s, ⟨0, B⟩) := by
  have h : ask (qRun p s) = compileQuestion p ask s := by
    induction p generalizing s with
    | nil => rfl
    | cons g gs ih => exact ih (qGate n g.forward s)
  unfold boundaryExecute
  dsimp only
  rw [qRun_rewind, h]

/-- A pair identified by one reading and separated by another obstructs
    every decoder of the second from the first. -/
theorem question_separates {S Y : Type} (read : S → Y) (ask : S → Bool)
    (x y : S) (same : read x = read y) (apart : ask x ≠ ask y) :
    ¬ ∃ d : Y → Bool, ∀ s, d (read s) = ask s := by
  rintro ⟨d, hd⟩
  exact apart ((hd x).symm.trans ((congrArg d same).trans (hd y)))

def intensities (s : Int × Int) := (s.1*s.1, s.2*s.2)
def darkPort (s : Int × Int) :=
  decide ((s.1 - s.2)*(s.1 - s.2) > (s.1 + s.2)*(s.1 + s.2))

theorem two_ports : ¬ ∃ d : Int × Int → Bool, ∀ s, d (intensities s) = darkPort s :=
  question_separates intensities darkPort (1,1) (1,-1) (by decide) (by decide)

/-- Strict refinement of observations. Each separate intensity is available
    from the signed pair. No function of both intensities retrieves the pair. -/
theorem finer_reading :
    (∃ d : Int × Int → Int × Int, ∀ s, d (id s) = intensities s) ∧
    ¬ ∃ d : Int × Int → Int × Int, ∀ s, d (intensities s) = id s := by
  refine ⟨⟨intensities, fun _ => rfl⟩, ?_⟩
  rintro ⟨d, hd⟩
  exact two_ports ⟨darkPort ∘ d, fun s => congrArg darkPort (hd s)⟩

/-- A realization of the compiled question. Its one finite table must halt
    with that answer within the stated debit, on every input. The debit
    allows setup even at width zero. All bit operations count. -/
structure Realization (f : DecisionProblem) (visits : (n : Nat) → qAddr n → Nat) where
  machine : Machine
  rate : PolyBound
  runs : ∀ n x, ∃ t, t ≤ rate.eval n * (visits n x + 1) ∧
    advance machine t (start machine n x) = .inl (f n x)

structure FQPWitness (B : Nat) (L : DecisionProblem) where
  w : Nat → Nat
  pWidth : PolyBound
  pLen : PolyBound
  pFlux : PolyBound
  qp : (n : Nat) → QProgram Int (w n)
  init : (n : Nat) → qAddr n → qNested Int (w n)
  readout : (n : Nat) → qNested Int (w n) → Bool
  hw : ∀ n, w n ≤ pWidth.eval n
  hl : ∀ n, (qp n).length ≤ pLen.eval n
  fbe : ∀ n, InFBE B (boundaryExecute B (qp n) (readout n))
  decides : ∀ n x, compileQuestion (qp n) (readout n) (init n x) = L n x
  flux_bound : ∀ n x, ∀ r ∈ roundTrip (qp n) (init n x), ∀ c ∈ r, c ≤ pFlux.eval n
  code : Realization (fun n x => compileQuestion (qp n) (readout n) (init n x))
    (fun n x => totalWork (roundTrip (qp n) (init n x)))

def InFQP (B : Nat) (L : DecisionProblem) : Prop := Nonempty (FQPWitness B L)

def pad (p : PolyBound) : PolyBound := ⟨p.c+1, p.k⟩

theorem pad_le (n : Nat) (p : PolyBound) : p.eval n + 1 ≤ (pad p).eval n := by
  have h : 0 < (n+1)^p.k := Nat.pow_pos (by omega)
  simp only [pad, PolyBound.eval, Nat.succ_mul]
  omega

def visitsBound (p w r : PolyBound) := polyMul (polyMul ⟨2,0⟩ (pad p)) (polyMul w r)

theorem roundTrip_bound {B : Nat} {L : DecisionProblem} (W : FQPWitness B L)
    (n : Nat) (x : qAddr n) :
    totalWork (roundTrip (W.qp n) (W.init n x)) ≤
      (visitsBound W.pLen W.pWidth W.pFlux).eval n := by
  have shape := rows_shape (W.qp n ++ qAdjoint (W.qp n)) (W.init n x)
  apply Nat.le_trans (totalWork_le _ (W.w n) (W.pFlux.eval n) shape.2 (W.flux_bound n x))
  apply polyMul_le _ (polyMul_le (W.hw n) (Nat.le_refl _))
  rw [shape.1, polyMul_eval]
  simp only [qAdjoint, List.length_append, List.length_map, List.length_reverse]
  have h := W.hl n
  have k := pad_le n W.pLen
  have he : (PolyBound.mk 2 0).eval n = 2 := by simp [PolyBound.eval]
  rw [he]
  omega

theorem FQP_subset_polyWork (B : Nat) (L : DecisionProblem) (h : InFQP B L) :
    InPolyWork L := by
  obtain ⟨W⟩ := h
  refine ⟨⟨W.code.machine, polyMul W.code.rate
    (pad (visitsBound W.pLen W.pWidth W.pFlux)), ?_⟩⟩
  intro n x
  obtain ⟨t, ht, ha⟩ := W.code.runs n x
  rw [← W.decides n x]
  apply advance_more _ ha
  exact Nat.le_trans ht (polyMul_le (Nat.le_refl _) (Nat.le_trans (Nat.succ_le_succ
    (roundTrip_bound W n x)) (pad_le n _)))

/-- The reversible circuit and its question have one implementation
    for all input lengths. -/
structure RevPWitness (L : DecisionProblem) where
  w : Nat → Nat
  pWidth : PolyBound
  pLen : PolyBound
  cp : (n : Nat) → ClProgram (w n)
  embed : (n : Nat) → qAddr n → qAddr (w n)
  readout : (n : Nat) → qAddr (w n) → Bool
  hw : ∀ n, w n ≤ pWidth.eval n
  hl : ∀ n, (cp n).length ≤ pLen.eval n
  decides : ∀ n x, readout n (clRunAddr (cp n) (embed n x)) = L n x
  code : PolyWorkWitness (fun n x => readout n (clRunAddr (cp n) (embed n x)))

def InRevP (L : DecisionProblem) : Prop := Nonempty (RevPWitness L)

def readBasis {n : Nat} (r : qAddr n → Bool) (t : qNested Int n) : Bool :=
  (allQAddrs n).any (fun a => decide (qJoin n t a = 1) && r a)

theorem basis_question {n : Nat} (p : ClProgram n) (r : qAddr n → Bool) (x : qAddr n) :
    compileQuestion (liftClProgram Int p) (readBasis r) (ket x) = r (clRunAddr p x) := by
  have h := congrArg (fun z => z.2.1) (question_return 0 (liftClProgram Int p) (readBasis r) (ket x))
  dsimp only [boundaryExecute] at h
  rw [← h]
  apply Bool.eq_iff_iff.mpr
  rw [readBasis, List.any_eq_true]
  constructor
  · rintro ⟨a, _, ha⟩
    simp only [ket, liftClProgram_basis, Bool.and_eq_true, decide_eq_true_eq] at ha
    by_cases he : a = clRunAddr p x
    · exact he ▸ ha.2
    · simp [he] at ha
  · intro hr
    exact ⟨_, mem_allQAddrs n (clRunAddr p x), by simp [ket, liftClProgram_basis, hr]⟩

theorem revP_subset_FQP (B : Nat) (L : DecisionProblem) (h : InRevP L) : InFQP B L := by
  obtain ⟨W⟩ := h
  refine ⟨{
    w := W.w, pWidth := W.pWidth, pLen := W.pLen, pFlux := polyOne
    qp := fun n => liftClProgram Int (W.cp n)
    init := fun n x => ket (W.embed n x)
    readout := fun n => readBasis (W.readout n)
    hw := W.hw
    hl := fun n => by simpa [liftClProgram] using W.hl n
    fbe := fun n => classical_in_FBE B (W.cp n) _
    decides := fun n x => (basis_question _ _ _).trans (W.decides n x)
    flux_bound := ?_
    code := ⟨W.code.machine, W.code.clock, ?_⟩
  }⟩
  · intro n x r hr c hc
    have join : liftClProgram Int (W.cp n) ++ qAdjoint (liftClProgram Int (W.cp n)) =
        liftClProgram Int (W.cp n ++ clBack (W.cp n)) := by
      simp only [liftClProgram, qAdjoint, clBack, List.map_append, List.map_reverse, List.map_map]
      rfl
    unfold roundTrip at hr
    rw [join] at hr
    rw [basis_rows _ _ r hr] at hc
    have eq := List.eq_of_mem_replicate hc
    simp [eq, polyOne, PolyBound.eval]
  · intro n x
    refine ⟨W.code.clock.eval n, ?_, ?_⟩
    · exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    · rw [basis_question]
      exact W.code.decides n x

/-- Reversible involutory XOR gate realizing any deterministic classical evaluator on width `n + 1`. -/
def evalInvolution {n : Nat} (f : qAddr n → Bool) : ClPerm (n + 1) where
  fwd := fun p => (Bool.xor p.1 (f p.2), p.2)
  rev := fun p => (Bool.xor p.1 (f p.2), p.2)
  left_inv := fun p => by
    obtain ⟨b, x⟩ := p
    change (Bool.xor (Bool.xor b (f x)) (f x), x) = (b, x)
    cases b <;> cases f x <;> rfl
  right_inv := fun p => by
    obtain ⟨b, x⟩ := p
    change (Bool.xor (Bool.xor b (f x)) (f x), x) = (b, x)
    cases b <;> cases f x <;> rfl

def computed (M : Machine) (p : PolyBound) (n : Nat) (x : qAddr n) : Bool :=
  match advance M (p.eval n) (start M n x) with
  | .inl a => a
  | .inr _ => false

theorem polyWork_subset_FQP (B : Nat) (L : DecisionProblem) (h : InPolyWork L) : InFQP B L := by
  obtain ⟨W⟩ := h
  apply revP_subset_FQP
  have eq (n : Nat) (x : qAddr n) :
      Bool.xor false (computed W.machine W.clock n x) = L n x := by
    simp [computed, W.decides n x]
  exact ⟨{
    w := fun n => n+1, pWidth := polyLinear, pLen := polyOne
    cp := fun n => [evalInvolution (computed W.machine W.clock n)]
    embed := fun _ x => (false, x)
    readout := fun _ y => y.1
    hw := fun n => by simp [polyLinear, PolyBound.eval]
    hl := fun n => by simp [polyOne, PolyBound.eval]
    decides := eq
    code := ⟨W.machine, W.clock, fun n x => (W.decides n x).trans
      (congrArg Sum.inl (eq n x).symm)⟩
  }⟩

/-- R14(a) for realizations of the compiled question with polynomial
    rate and measured polynomial flux. -/
theorem p_eq_fqp (B : Nat) (L : DecisionProblem) : InPolyWork L ↔ InFQP B L :=
  ⟨polyWork_subset_FQP B L, FQP_subset_polyWork B L⟩

#print axioms start_ne_halt
#print axioms ket_profile
#print axioms basis_rows
#print axioms question_return
#print axioms question_separates
#print axioms two_ports
#print axioms finer_reading
#print axioms roundTrip_bound
#print axioms basis_question

/-! ### Phi-Fibonacci-Zeckendorf reversible circulation & `glean.sight` orbit injectivity -/

def qTimes {α : Type} (f : α → α) : Nat → α → α
  | 0, a => a
  | n + 1, a => f (qTimes f n a)

theorem qTimes_add {α : Type} (f : α → α) (m n : Nat) (a : α) :
    qTimes f (m + n) a = qTimes f m (qTimes f n a) := by
  induction m with
  | zero => simp [qTimes]
  | succ m ih => rw [Nat.succ_add]; simp [qTimes, ih]

def qFib : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n + 2 => qFib (n + 1) + qFib n

def fibLifts {α : Type} (L : Nat → α → α) : Prop :=
  (∀ a, L 1 a = L 0 (L 0 a)) ∧ (∀ j a, L (j + 2) a = L (j + 1) (L j a))

theorem fib_rung {α : Type} (L : Nat → α → α) (h : fibLifts L) :
    ∀ j a, L j a = qTimes (L 0) (qFib (j + 2)) a := by
  intro j
  induction j using Nat.strongRecOn with
  | _ j ih =>
    intro a
    match j with
    | 0 => simp [qFib, qTimes]
    | 1 =>
      have h1 := h.1 a
      simpa [qFib, qTimes] using h1
    | k + 2 =>
      rw [h.2 k a]
      have ih1 := ih (k + 1) (by omega)
      have ih0 := ih k (by omega)
      rw [ih0 a, ih1 (qTimes (L 0) (qFib (k + 2)) a), ← qTimes_add]
      rfl

def zeckSum : List Nat → Nat
  | [] => 0
  | j :: js => qFib (j + 2) + zeckSum js

def fibCross {α : Type} (L : Nat → α → α) (zs : List Nat) (a : α) : α :=
  zs.foldl (fun s j => L j s) a

theorem fib_ladder_exact {α : Type} (L : Nat → α → α) (h : fibLifts L) (zs : List Nat) (a : α) :
    fibCross L zs a = qTimes (L 0) (zeckSum zs) a := by
  induction zs generalizing a with
  | nil => simp [fibCross, zeckSum, qTimes]
  | cons j js ih =>
    change fibCross L js (L j a) = qTimes (L 0) (qFib (j + 2) + zeckSum js) a
    rw [ih (L j a), fib_rung L h j a, ← qTimes_add, Nat.add_comm]

def fibStepFwd (p : Int × Int) : Int × Int := (p.2, p.1 + p.2)
def fibStepRev (p : Int × Int) : Int × Int := (p.2 - p.1, p.1)

theorem fibStep_inv (p : Int × Int) :
    fibStepRev (fibStepFwd p) = p ∧ fibStepFwd (fibStepRev p) = p := by
  cases p with
  | mk u v => constructor <;> simp [fibStepFwd, fibStepRev] <;> omega

def modRung (N a j y : Nat) : Nat := (y * (a ^ qFib (j + 2))) % N

theorem modRung_fibLifts (N a : Nat) : fibLifts (modRung N a) := by
  constructor
  · intro y
    unfold modRung
    have hpow : a ^ qFib 3 = a ^ qFib 2 * a ^ qFib 2 := by
      simp [qFib, Nat.pow_succ, Nat.pow_zero]
    rw [hpow, Nat.mod_mul_mod, Nat.mul_assoc]
  · intro j y
    unfold modRung
    have hfib : qFib (j + 4) = qFib (j + 3) + qFib (j + 2) := rfl
    change (y * a ^ qFib (j + 4)) % N = (((y * a ^ qFib (j + 2)) % N) * a ^ qFib (j + 3)) % N
    rw [hfib, Nat.pow_add, Nat.mul_comm (a ^ qFib (j + 3)) (a ^ qFib (j + 2)), Nat.mod_mul_mod, Nat.mul_assoc]

theorem modexp_fib_ladder (N a : Nat) (zs : List Nat) (y : Nat) :
    fibCross (modRung N a) zs y = qTimes (modRung N a 0) (zeckSum zs) y :=
  fib_ladder_exact (modRung N a) (modRung_fibLifts N a) zs y

private theorem qSight_iter {G Q : Type} (π : G → Q) (F : G → G) (Fq : Q → Q)
    (h : ∀ g, π (F g) = Fq (π g)) (n : Nat) (g : G) :
    π (qTimes F n g) = qTimes Fq n (π g) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [qTimes, h, ih]

theorem sight_orbit_injective {G Q Y : Type}
    (π : G → Q) (F : G → G) (Fq : Q → Q) (D : G → Y) (Dq : Q → Y)
    (h_comm : ∀ g, π (F g) = Fq (π g))
    (h_read : ∀ g, D g = Dq (π g))
    (g₀ : G) (r : Nat)
    (h_period : qTimes F r g₀ = g₀)
    (h_sep : ∀ k, 0 < k → k < r → D (qTimes F k g₀) ≠ D g₀)
    (i j : Nat) (hi : i < r) (hj : j < r)
    (h_eq : π (qTimes F i g₀) = π (qTimes F j g₀)) :
    i = j := by
  match Nat.lt_trichotomy i j with
  | Or.inl hlt =>
    exfalso
    let shift := r - j
    have h1 : π (qTimes F (shift + i) g₀) = π (qTimes F (shift + j) g₀) := by
      rw [qTimes_add, qTimes_add]
      rw [qSight_iter π F Fq h_comm shift (qTimes F i g₀)]
      rw [qSight_iter π F Fq h_comm shift (qTimes F j g₀)]
      rw [h_eq]
    have hshift_j : shift + j = r := by omega
    rw [hshift_j, h_period] at h1
    have hD : D (qTimes F (shift + i) g₀) = D g₀ := by
      rw [h_read, h_read, h1]
    exact h_sep (shift + i) (by omega) (by omega) hD
  | Or.inr (Or.inl heq) => exact heq
  | Or.inr (Or.inr hgt) =>
    exfalso
    let shift := r - i
    have h1 : π (qTimes F (shift + j) g₀) = π (qTimes F (shift + i) g₀) := by
      rw [qTimes_add, qTimes_add]
      rw [qSight_iter π F Fq h_comm shift (qTimes F j g₀)]
      rw [qSight_iter π F Fq h_comm shift (qTimes F i g₀)]
      rw [h_eq]
    have hshift_i : shift + i = r := by omega
    rw [hshift_i, h_period] at h1
    have hD : D (qTimes F (shift + j) g₀) = D g₀ := by
      rw [h_read, h_read, h1]
    exact h_sep (shift + j) (by omega) (by omega) hD

end Revertere

open Revertere in
#print axioms revP_subset_FQP
open Revertere in
#print axioms FQP_subset_polyWork
open Revertere in
#print axioms polyWork_subset_FQP
open Revertere in
#print axioms p_eq_fqp
open Revertere in
#print axioms fib_rung
open Revertere in
#print axioms fib_ladder_exact
open Revertere in
#print axioms fibStep_inv
open Revertere in
#print axioms modRung_fibLifts
open Revertere in
#print axioms modexp_fib_ladder
open Revertere in
#print axioms sight_orbit_injective
