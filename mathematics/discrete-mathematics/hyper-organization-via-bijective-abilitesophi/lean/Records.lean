import Wiring

/-! Finite records in §§2, 8 and 20. Number the low wire zero as in the
integer verifier. Kernel reduction is used only on the finite schedules and
their counts. The transfer and inverse proofs quantify over all input words. -/
noncomputable section
namespace Abilitesophi.Records
open Finset Wiring
open Projection (Bits)

abbrev Corner := Bool × Bool × Bool
abbrev Face := Bool × Bool

def turn (v : Corner) : Corner := (v.1,v.2.1,v.2.2 ^^ v.1 ^^ v.2.1)
def parity (v : Corner) := v.1 ^^ v.2.1 ^^ v.2.2
def lamp (s : Bool) (u : Face) := turn (u.1,u.2,s)
def square : List Face := [(false,false),(false,true),(true,false),(true,true)]

theorem restores : ∀ v : Corner, turn (turn v) = v := by decide
theorem setting : ∀ (s : Bool) (u : Face), parity (lamp s u) = s := by decide
theorem even_corners : square.map (lamp false) =
    [(false,false,false),(false,true,true),(true,false,true),(true,true,false)] := by decide
theorem odd_corners : square.map (lamp true) =
    [(false,false,true),(false,true,false),(true,false,false),(true,true,true)] := by decide

def front (v : Corner) : Face := (v.1,v.2.2)
def side (v : Corner) : Face := (v.2.1,v.2.2)
def floorView (v : Corner) : Face := (v.1,v.2.1)

theorem each_once : ∀ (s : Bool) (u : Face),
    (square.map (front ∘ lamp s)).count u = 1 ∧
    (square.map (side ∘ lamp s)).count u = 1 ∧
    (square.map (floorView ∘ lamp s)).count u = 1 := by decide

def recover (f g : Face) : Corner := (f.1,g.1,f.2)
theorem two_walls : ∀ v : Corner, recover (front v) (side v) = v := by decide
theorem one_trial : ∀ (s : Bool) (u : Face),
    parity (recover (front (lamp s u)) (side (lamp s u))) = s := by decide

/-- A permutation of side frames keeps each side frequency and every matched
height. All reconstructed settings nevertheless reverse. -/
def reframe (u : Face) : Face := (!u.1,!u.2)
theorem reframe_twice : ∀ u, reframe (reframe u) = u := by decide
theorem same_catalogue : ∀ (s : Bool) (u : Face),
    (square.map (side ∘ lamp s ∘ reframe)).count u =
    (square.map (side ∘ lamp s)).count u := by decide
theorem shuffled : ∀ (s : Bool) (u : Face),
    (front (lamp s u)).2 = (side (lamp s (reframe u))).2 ∧
    recover (front (lamp s u)) (side (lamp s (reframe u))) = lamp (!s) (u.1,!u.2) := by decide

abbrev Gate := ℕ × ℕ
abbrev Level := List Gate

def xorAt (g : Gate) (x : Bits ℕ) : Bits ℕ := fun i =>
  if i = g.1 then x i ^^ x g.2 else x i

def flip (S : Finset ℕ) (j : ℕ) := if j ∈ S then S.erase j else insert j S
def update (S : Finset ℕ) (g : Gate) := if g.1 ∈ S then flip S g.2 else S

theorem sign_pair (a b : Bool) : Wiring.sign (a ^^ b) = Wiring.sign a * Wiring.sign b := by
  cases a <;> cases b <;> simp [Wiring.sign]

theorem sign_sq (a : Bool) : Wiring.sign a * Wiring.sign a = 1 := by
  cases a <;> simp [Wiring.sign]

theorem flip_mark (S : Finset ℕ) (j : ℕ) (x : Bits ℕ) :
    marks (flip S j) x = marks S x * Wiring.sign (x j) := by
  unfold flip marks
  split
  next h =>
    rw [← prod_erase_mul _ _ h,mul_assoc,sign_sq,mul_one]
  next h => rw [prod_insert h,mul_comm]

theorem outside (S : Finset ℕ) (g : Gate) (x : Bits ℕ) (h : g.1 ∉ S) :
    marks S (xorAt g x) = marks S x := by
  apply prod_congr rfl
  intro i hi
  have hn : i ≠ g.1 := by rintro rfl; exact h hi
  simp [xorAt,hn]

theorem preserve (S : Finset ℕ) (g : Gate) (x : Bits ℕ) (h : g.1 ≠ g.2) :
    marks (update S g) (xorAt g x) = marks S x := by
  unfold update
  split
  next hs =>
    rw [flip_mark]
    have e : marks S (xorAt g x) = marks S x * Wiring.sign (x g.2) := by
      have k := outside (S.erase g.1) g x (notMem_erase _ _)
      unfold marks at k ⊢
      rw [← prod_erase_mul _ _ hs,k,← prod_erase_mul S (fun i => Wiring.sign (x i)) hs]
      simp [xorAt,sign_pair,mul_assoc]
    rw [e,show xorAt g x g.2 = x g.2 from ite_eq_right h.symm,mul_assoc,sign_sq,mul_one]
  next hs => exact outside S g x hs

def ports (gs : Level) := gs.flatMap fun g => [g.1,g.2]
def run (gs : Level) (x : Bits ℕ) := gs.foldl (fun y g => xorAt g y) x

theorem run_cons (g : Gate) (gs : Level) (x : Bits ℕ) :
    run (g::gs) x = run gs (xorAt g x) := rfl

theorem pass (gs : Level) (x : Bits ℕ) (S : Finset ℕ) (h : (ports gs).Nodup) :
    marks (gs.foldl update S) (run gs x) = marks S x := by
  induction gs generalizing x S with
  | nil => rfl
  | cons g gs ih =>
    change (g.1 :: g.2 :: ports gs).Nodup at h
    simp only [List.nodup_cons,List.mem_cons,not_or] at h
    rw [run_cons,List.foldl_cons,ih _ _ h.2.2,preserve _ _ _ h.1.1]

theorem xor_inverse (g : Gate) (x : Bits ℕ) (h : g.1 ≠ g.2) : xorAt g (xorAt g x) = x := by
  funext i
  by_cases hi : i = g.1 <;> simp [xorAt,hi,h.symm]

theorem xor_commute (g f : Gate) (x : Bits ℕ)
    (h : g.1 ≠ f.1) (k : g.2 ≠ f.1) (l : g.1 ≠ f.2) :
    xorAt g (xorAt f x) = xorAt f (xorAt g x) := by
  funext i
  by_cases hi : i = g.1
  · simp [xorAt,hi,h,k]
  · by_cases hi' : i = f.1 <;> simp [xorAt,hi,hi',h.symm,l.symm]

theorem commute (g : Gate) (gs : Level) (x : Bits ℕ) (a : g.1 ∉ ports gs) (b : g.2 ∉ ports gs) :
    xorAt g (run gs x) = run gs (xorAt g x) := by
  induction gs generalizing x with
  | nil => rfl
  | cons f gs ih =>
    change g.1 ∉ f.1 :: f.2 :: ports gs at a
    change g.2 ∉ f.1 :: f.2 :: ports gs at b
    simp only [List.mem_cons,not_or] at a b
    rw [run_cons,run_cons,ih _ a.2.2 b.2.2,xor_commute g f x a.1 b.1 a.2.1]

theorem run_twice (gs : Level) (x : Bits ℕ) (h : (ports gs).Nodup) :
    run gs (run gs x) = x := by
  induction gs generalizing x with
  | nil => rfl
  | cons g gs ih =>
    change (g.1 :: g.2 :: ports gs).Nodup at h
    simp only [List.nodup_cons,List.mem_cons,not_or] at h
    rw [run_cons,run_cons,commute _ _ _ h.1.2 h.2.1,xor_inverse g x h.1.1,ih x h.2.2]

def replay (ls : List Level) (x : Bits ℕ) := ls.foldl (fun y g => run g y) x
def carry (ls : List Level) (S : Finset ℕ) := ls.foldl (fun T g => g.foldl update T) S

theorem run_append (ls ms : List Level) (x : Bits ℕ) :
    replay (ls ++ ms) x = replay ms (replay ls x) := List.foldl_append

theorem round_trip (ls : List Level) (x : Bits ℕ) (h : ∀ g ∈ ls, (ports g).Nodup) :
    replay ls.reverse (replay ls x) = x := by
  induction ls generalizing x with
  | nil => rfl
  | cons g ls ih =>
    rw [List.reverse_cons,run_append]
    change run g (replay ls.reverse (replay ls (run g x))) = _
    rw [ih _ (fun j hj => h j (List.mem_cons_of_mem g hj)),run_twice g x (h g (by simp))]

theorem carried (ls : List Level) (x : Bits ℕ) (S : Finset ℕ) (h : ∀ g ∈ ls, (ports g).Nodup) :
    marks (carry ls S) (replay ls x) = marks S x := by
  induction ls generalizing S x with
  | nil => rfl
  | cons g ls ih =>
    change marks (carry ls (g.foldl update S)) (replay ls (run g x)) = _
    rw [ih _ _ (fun j hj => h j (List.mem_cons_of_mem g hj)),pass _ _ _ (h g (by simp))]

inductive Layout | doubling | endpoint
open Layout

def nextLevel (kind : Layout) (n w : ℕ) : Level :=
  match kind with
  | endpoint => [(w-1,w)]
  | doubling => (List.range (min w (n-w))).map (fun i => (i,w+i))

def plan (kind : Layout) (n : ℕ) : ℕ → ℕ → List Level
  | 0,_ => []
  | k+1,w =>
    if w < n then
      let g := nextLevel kind n w
      g :: plan kind n k (w + g.length)
    else []

def outwards (kind : Layout) (n : ℕ) := plan kind n n 1
def journey (kind : Layout) (n : ℕ) := outwards kind n ++ (outwards kind n).reverse
def marked (kind : Layout) (n t : ℕ) := carry ((journey kind n).take t) {0}
def atFrame (kind : Layout) (n t : ℕ) := replay ((journey kind n).take t)
def frames (kind : Layout) (n : ℕ) := (journey kind n).length+1
def widths (kind : Layout) (n : ℕ) :=
  (List.range (frames kind n)).map fun t => (marked kind n t).card

def predicted (kind : Layout) (n t : ℕ) :=
  let d := min t (2*(outwards kind n).length - t)
  match kind with
  | doubling => min n (2^d)
  | endpoint => d + 1

def depthAt (kind : Layout) (n t : ℕ) := min t (2*(outwards kind n).length - t)
def partialPlan (kind : Layout) (n t : ℕ) :=
  (outwards kind n).take (depthAt kind n t)
def backtrack (kind : Layout) (n t : ℕ) :=
  ((outwards kind n).drop (depthAt kind n t)).take (t-(outwards kind n).length)

def check (kind : Layout) (n : ℕ) : Bool :=
  ((journey kind n).all (fun g => decide (ports g).Nodup && (ports g).all (· < n))) &&
  ((List.range (frames kind n)).all (fun t =>
    decide (marked kind n t = range (predicted kind n t)) &&
    decide ((journey kind n).take t = partialPlan kind n t ++
      (backtrack kind n t ++ (backtrack kind n t).reverse))))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1600000 in
theorem finite_plans : (List.range 10).all (fun i => check doubling (i+1) &&
    check endpoint (i+1)) = true := by decide +kernel

theorem ten_double : widths doubling 10 = [1,2,4,8,10,8,4,2,1] := by decide +kernel
theorem ten_line : widths endpoint 10 =
    [1,2,3,4,5,6,7,8,9,10,9,8,7,6,5,4,3,2,1] := by decide +kernel

theorem verified (kind : Layout) {n : ℕ} (hn : 1 ≤ n) (hn' : n ≤ 10) :
    (∀ g ∈ journey kind n, (ports g).Nodup ∧ ∀ i ∈ ports g, i < n) ∧
    (∀ t < frames kind n, marked kind n t = range (predicted kind n t) ∧
       (journey kind n).take t = partialPlan kind n t ++
          (backtrack kind n t ++ (backtrack kind n t).reverse)) := by
  have v := List.all_eq_true.mp finite_plans (n-1) (List.mem_range.mpr (by omega))
  rw [Nat.sub_add_cancel hn,Bool.and_eq_true] at v
  have h : check kind n = true := by cases kind; exact v.1; exact v.2
  simpa only [check,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,List.mem_range] using h

theorem frame (kind : Layout) {n t : ℕ} (hn : 1 ≤ n) (hn' : n ≤ 10)
    (ht : t < frames kind n) (x : Bits ℕ) :
    marks (range (predicted kind n t)) (atFrame kind n t x) = Wiring.sign (x 0) ∧
    replay (partialPlan kind n t).reverse (atFrame kind n t x) = x := by
  obtain ⟨valid,correct⟩ := verified kind hn hn'
  have clean (g : Level) (hg : g ∈ (journey kind n).take t) : (ports g).Nodup :=
    (valid g (List.mem_of_mem_take hg)).1
  obtain ⟨s,h⟩ := correct t ht
  constructor
  · rw [← s,marked,atFrame,carried _ _ _ clean]
    simp [marks]
  · rw [h] at clean
    have f : ∀ g ∈ partialPlan kind n t, (ports g).Nodup :=
      fun g hg => clean g (List.mem_append_left _ hg)
    have r : ∀ g ∈ backtrack kind n t, (ports g).Nodup :=
      fun g hg => clean g (List.mem_append_right _ (List.mem_append_left _ hg))
    rw [atFrame,h,run_append,run_append,round_trip _ _ r,round_trip _ _ f]

theorem home (kind : Layout) {n : ℕ} (hn : 1 ≤ n) (hn' : n ≤ 10) (x : Bits ℕ) :
    replay (journey kind n) x = x := by
  rw [journey,run_append]
  exact round_trip _ x fun g hg => ((verified kind hn hn').1 g (List.mem_append_left _ hg)).1

/-- A projected cell assigns each wire one of three states, absent, zero or
one. This counts even the empty selection and every zero-mass address. -/
theorem word_and_cell_counts (n : ℕ) :
    Fintype.card (Bits (Fin n)) = 2^n ∧ Fintype.card (Finset (Fin n)) = 2^n ∧
    Fintype.card (Fin n → Option Bool) = 3^n := by
  simp [Bits]

def laws : List (ℕ × ℕ) := [(1,0),(3,1),(1,1)]
theorem preparations : laws.map (fun p => (p.2:ℚ) / (p.1 + p.2 : ℕ)) = [0,1/4,1/2] := by
  norm_num [laws]

def snapshots (n : ℕ) := frames doubling n + frames endpoint n
def tally (per : ℕ → ℕ) :=
  ((List.range 10).map fun i => snapshots (i+1) * per (i+1)).sum

theorem receipt :
    tally (fun _ => 1) = 160 ∧
    tally (fun n => 2^n) = 52140 ∧
    tally (fun n => 3^n) = 2371524 ∧
    laws.length * tally (fun n => 2^n) = 156420 ∧
    laws.length * tally (fun n => 3^n) = 7114572 := by decide +kernel


theorem depths : (List.range 10).all (fun a =>
    let n := a+1
    let d := (outwards doubling n).length
    decide ((outwards endpoint n).length = a ∧ n ≤ 2^d ∧ (d = 0 ∨ 2^(d-1) < n))) = true :=
  by decide +kernel

theorem clock {n t : ℕ} (hn : 1 ≤ n) (hn' : n ≤ 10) (ht : t ≤ n-1) :
    predicted endpoint n t = t+1 ∧ predicted endpoint n (2*(n-1)-t) = t+1 := by
  have h := List.all_eq_true.mp depths (n-1) (List.mem_range.mpr (by omega))
  simp only [Nat.sub_add_cancel hn,decide_eq_true_eq] at h
  simp only [predicted,h.1]
  omega

end Abilitesophi.Records
