import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Abel

/-! Conservation, nested cuts and the full fibres of the four-coordinate turn.
An edge index can occur alongside parallel edges, reversed edges and loops.
The weight laws require only an additive commutative group. -/
noncomputable section
namespace Abilitesophi.Circulation
open Finset
open scoped Classical

section Graph
variable {V W P E G : Type*} [AddCommGroup G]

/-- The reading adds a weight at its tail and subtracts it at its head. -/
def change [Fintype E] (tail head : E → V) (d : E → G) (v : V) : G :=
  ∑ e, ((if tail e = v then d e else 0) - (if head e = v then d e else 0))

def balance [Fintype V] (S : Set V) (r : V → G) : G :=
  ∑ v ∈ univ.filter (fun v => v ∈ S), r v

def crossing (S : Set V) (a b : V) (w : G) : G :=
  if a ∈ S ∧ b ∉ S then w else if a ∉ S ∧ b ∈ S then -w else 0

theorem internal {S : Set V} {a b : V} (ha : a ∈ S) (hb : b ∈ S) (w : G) :
    crossing S a b w = 0 := by simp [crossing,ha,hb]

theorem crossing_eq (S : Set V) (a b : V) (w : G) :
    crossing S a b w = (if a ∈ S then w else 0) - (if b ∈ S then w else 0) := by
  by_cases ha : a ∈ S <;> by_cases hb : b ∈ S <;> simp [crossing,ha,hb]

variable [Fintype V] [Fintype E]

theorem cut_balance (tail head : E → V) (d : E → G) (S : Set V) :
    balance S (change tail head d) = ∑ e, crossing S (tail e) (head e) (d e) := by
  unfold balance change
  rw [sum_comm]
  apply sum_congr rfl
  intro e _
  rw [crossing_eq,sum_sub_distrib]
  simp

theorem conservation (tail head : E → V) (d : E → G) :
    ∑ v, change tail head d v = 0 := by
  simpa [balance,crossing] using cut_balance tail head d Set.univ

/-- Each descendant has one parent. An empty class is allowed. -/
def aggregate (parent : V → W) (r : V → G) (w : W) : G :=
  ∑ v, if parent v = w then r v else 0

theorem pullback [Fintype W] (parent : V → W) (S : Set W) (r : V → G) :
    balance S (aggregate parent r) = balance (parent ⁻¹' S) r := by
  unfold balance aggregate
  rw [sum_comm]
  simp [sum_filter]

theorem aggregate_fibre (parent : V → W) (r : V → G) (w : W) :
    aggregate parent r w = balance (parent ⁻¹' {w}) r := by
  simp [aggregate,balance,sum_filter]

theorem aggregate_comp [Fintype W] (f : V → W) (g : W → P) (r : V → G) :
    aggregate g (aggregate f r) = aggregate (g ∘ f) r := by
  funext p
  rw [aggregate_fibre,pullback,aggregate_fibre]
  rfl

theorem coarse_change (parent : V → W) (tail head : E → V) (d : E → G) :
    aggregate parent (change tail head d) = change (parent ∘ tail) (parent ∘ head) d := by
  funext w
  rw [aggregate_fibre,cut_balance]
  simp only [crossing_eq,Set.mem_preimage,Set.mem_singleton_iff,change,Function.comp_apply]

theorem descendant_cut [Fintype W] (parent : V → W) (tail head : E → V)
    (d : E → G) (S : Set W) :
    balance S (aggregate parent (change tail head d)) =
      ∑ e, crossing (parent ⁻¹' S) (tail e) (head e) (d e) := by
  rw [pullback,cut_balance]

/-- Even an arbitrary change of the internal weights leaves the cut unchanged. -/
theorem cut_congr (tail head : E → V) (d e : E → G) (S : Set V)
    (same : ∀ i, ¬(tail i ∈ S ↔ head i ∈ S) → d i = e i) :
    balance S (change tail head d) = balance S (change tail head e) := by
  rw [cut_balance,cut_balance]
  apply sum_congr rfl
  intro i _
  by_cases h : tail i ∈ S ↔ head i ∈ S
  · by_cases ht : tail i ∈ S
    · rw [internal ht (h.mp ht),internal ht (h.mp ht)]
    · have hh := mt h.mpr ht
      simp [crossing,ht,hh]
  · rw [same i h]

end Graph

section Nested
variable {L : ℕ → Type*} (parent : ∀ i, L (i+1) → L i)

def ancestor : (n : ℕ) → L n → L 0
  | 0 => id
  | n+1 => ancestor n ∘ parent n

variable [∀ i, Fintype (L i)] {G : Type*} [AddCommGroup G]

def collapse : (n : ℕ) → (L n → G) → L 0 → G
  | 0, r => r
  | n+1, r => collapse n (aggregate (parent n) r)

theorem all_levels (n : ℕ) (r : L n → G) :
    collapse parent n r = aggregate (ancestor parent n) r := by
  induction n with
  | zero =>
    funext v
    simp only [collapse,ancestor,aggregate,id_eq]
    rw [sum_eq_single v]
    · simp
    · intro w _ h
      simp [h]
    · simp
  | succ n ih => rw [collapse,ih,aggregate_comp,ancestor]

theorem finite_depth {E : Type*} [Fintype E] (n : ℕ)
    (tail head : E → L n) (d : E → G) (S : Set (L 0)) :
    balance S (collapse parent n (change tail head d)) =
      ∑ e, crossing (ancestor parent n ⁻¹' S) (tail e) (head e) (d e) := by
  rw [all_levels,descendant_cut]
end Nested

/-! The four-coordinate arrow system. -/
inductive Corner where
  | x | y | z | w
  deriving DecidableEq

inductive Arrow where
  | xy | xz | xw | yz | yw | zw
  deriving DecidableEq

open Corner Arrow

instance : Fintype Corner := ⟨{x,y,z,w},by intro v; cases v <;> simp⟩
instance : Fintype Arrow := ⟨{xy,xz,xw,yz,yw,zw},by intro e; cases e <;> simp⟩

def start : Arrow → Corner
  | xy | xz | xw => x
  | yz | yw => y
  | zw => z

def stop : Arrow → Corner
  | xy => y
  | xz | yz => z
  | xw | yw | zw => w

variable {G : Type*} [AddCommGroup G]

def pulsar (d : Arrow → G) : Corner → G
  | x => d xy + d xz + d xw
  | y => -d xy + d yz + d yw
  | z => -d xz - d yz + d zw
  | w => -d xw - d yw - d zw

theorem pulsar_change (d : Arrow → G) : pulsar d = change start stop d := by
  have arrows : (univ : Finset Arrow) = {xy,xz,xw,yz,yw,zw} := by
    ext e
    cases e <;> simp
  funext v
  cases v <;> simp [change,arrows,start,stop,pulsar] <;> abel

theorem pulsar_sum (d : Arrow → G) :
    pulsar d x + pulsar d y + pulsar d z + pulsar d w = 0 := by
  simp only [pulsar]
  abel

theorem fourth (d : Arrow → G) :
    pulsar d w = -(pulsar d x + pulsar d y + pulsar d z) := by
  simp only [pulsar]
  abel

def ZeroSum (r : Corner → G) := r x + r y + r z + r w = 0

/-- The arrows ending at w give one right inverse on the zero-sum hyperplane. -/
def tree (r : Corner → G) : Arrow → G
  | xw => r x
  | yw => r y
  | zw => r z
  | _ => 0

theorem tree_inverse {r : Corner → G} (h : ZeroSum r) : pulsar (tree r) = r := by
  funext i
  cases i
  · simp [pulsar,tree]
  · simp [pulsar,tree]
  · simp [pulsar,tree]
  · have hw : r w = -(r x + r y + r z) :=
      eq_neg_of_add_eq_zero_left ((add_comm _ _).trans h)
    simp only [pulsar,tree,hw]
    abel

theorem image (r : Corner → G) : (∃ d, pulsar d = r) ↔ ZeroSum r := by
  constructor
  · rintro ⟨d,rfl⟩
    exact pulsar_sum d
  · exact fun h => ⟨tree r,tree_inverse h⟩

/-- The free coordinates follow xyw, xzw and yzw, in this order. -/
def cycles (p : G × G × G) : Arrow → G
  | xy => p.1
  | xz => p.2.1
  | yz => p.2.2
  | xw => -p.1 - p.2.1
  | yw => p.1 - p.2.2
  | zw => p.2.1 + p.2.2

def free (d : Arrow → G) := (d xy,d xz,d yz)

theorem split_cycles (a b c : G) :
    cycles (a,b,c) = cycles (a,0,0) + cycles (0,b,0) + cycles (0,0,c) := by
  funext i
  cases i <;> simp [cycles,sub_eq_add_neg]

theorem cycles_zero (p : G × G × G) : pulsar (cycles p) = 0 := by
  funext i
  cases i <;> simp only [cycles,pulsar,Pi.zero_apply] <;> abel

theorem independent (a b c : G) :
    cycles (a,0,0) + cycles (0,b,0) + cycles (0,0,c) = 0 ↔
      a = 0 ∧ b = 0 ∧ c = 0 := by
  rw [← split_cycles]
  constructor
  · intro h
    exact ⟨congrFun h xy,congrFun h xz,congrFun h yz⟩
  · rintro ⟨rfl,rfl,rfl⟩
    funext i
    cases i <;> simp [cycles]

theorem recovery (d : Arrow → G) :
    tree (pulsar d) + cycles (free d) = d := by
  funext i
  cases i <;> simp [tree,pulsar,cycles,free] <;> abel

theorem pulsar_add (d e : Arrow → G) : pulsar (d+e) = pulsar d + pulsar e := by
  funext i
  cases i <;> simp only [pulsar,Pi.add_apply] <;> abel

/-- Each zero-sum reading admits exactly one lift per triple of triangle turns. -/
def fibre (r : Corner → G) (h : ZeroSum r) :
    (G × G × G) ≃ {d : Arrow → G // pulsar d = r} where
  toFun p := ⟨tree r + cycles p, by rw [pulsar_add,tree_inverse h,cycles_zero,add_zero]⟩
  invFun d := free d.val
  left_inv p := by simp [free,tree,cycles]
  right_inv d := by
    apply Subtype.ext
    change tree r + cycles (free d.val) = d.val
    simpa only [d.property] using recovery d.val

theorem kernel (d : Arrow → G) :
    pulsar d = 0 ↔ ∃! p, cycles p = d := by
  constructor
  · intro hd
    have z : tree (0 : Corner → G) = 0 := by
      funext i
      cases i <;> rfl
    refine ⟨free d,by simpa only [hd,z,zero_add] using recovery d,?_⟩
    rintro p rfl
    rfl
  · rintro ⟨p,rfl,_⟩
    exact cycles_zero p

/-- These are the actual recorded edge increments. No inference of an omitted
triangle parameter is needed to play them in reverse. -/
def forward (r : Corner → G) (ds : List (Arrow → G)) :=
  ds.foldl (fun state d => state + pulsar d) r

def backward (r : Corner → G) (ds : List (Arrow → G)) :=
  ds.reverse.foldl (fun state d => state - pulsar d) r

theorem recorded_return (r : Corner → G) (ds : List (Arrow → G)) :
    backward (forward r ds) ds = r := by
  induction ds generalizing r with
  | nil => rfl
  | cons d ds ih =>
    unfold backward forward at *
    simp only [List.reverse_cons,List.foldl_append,List.foldl_cons,List.foldl_nil,ih,add_sub_cancel_right]

theorem recorded_inverse (r : Corner → G) (ds : List (Arrow → G)) :
    forward (backward r ds) ds = r := by
  induction ds generalizing r with
  | nil => rfl
  | cons d ds ih =>
    unfold backward forward at *
    rw [List.reverse_cons,List.foldl_append,List.foldl_cons]
    simp only [List.foldl_cons,List.foldl_nil,sub_add_cancel]
    exact ih r

end Abilitesophi.Circulation
