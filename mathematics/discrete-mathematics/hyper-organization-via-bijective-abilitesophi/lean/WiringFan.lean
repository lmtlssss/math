import Projection
import Mathlib.Data.Nat.Log
import Mathlib.Order.Interval.Finset.Fin

/-! Marked wires and fresh ports. Every gate has a unique root. Port
assignments are injective within each root, and every unused wire is idle. -/
noncomputable section
namespace Abilitesophi.Wiring
open Finset Projection
variable {I : Type}

def sign (b : Bool) : ℝ := if b then -1 else 1
def marks (S : Finset I) (x : Bits I) := ∏ i ∈ S, sign (x i)

theorem signs (S : Finset I) (x : Bits I) : marks S x = 1 ∨ marks S x = -1 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [marks]
  | @insert i S hi ih =>
    have e : marks (insert i S) x = sign (x i) * marks S x := prod_insert hi
    rcases ih with h|h <;> cases hx : x i <;> simp [e,sign,hx,h]

def toggle (z : ℝ) (b : Bool) := if z = 1 then b else !b

theorem toggle_twice (z : ℝ) (b : Bool) : toggle z (toggle z b) = b := by
  by_cases h : z = 1 <;> simp [toggle,h]

theorem toggle_sign (S : Finset I) (x : Bits I) (b : Bool) :
    sign (toggle (marks S x) b) = sign b * marks S x := by
  rcases signs S x with h|h <;> cases b <;> norm_num [h,sign,toggle]

structure Fan (I : Type) where
  old : Finset I
  fresh : Finset I
  split : Disjoint old fresh
  parent : I → I
  home : ∀ j ∈ fresh, parent j ∈ old

namespace Fan
variable [DecidableEq I] (f : Fan I)

def children (i : I) := f.fresh.filter (fun j => f.parent j = i)
def root (i : I) := if i ∈ f.fresh then f.parent i else i
def block (i : I) := insert (f.root i) (f.children (f.root i))

theorem old_root {i : I} (hi : i ∈ f.old) : f.root i = i :=
  ite_eq_right (Finset.disjoint_left.mp f.split hi)

theorem root_idem (i : I) : f.root (f.root i) = f.root i := by
  by_cases h : i ∈ f.fresh
  · rw [show f.root i = f.parent i from ite_eq_left h,f.old_root (f.home i h)]
  · rw [show f.root i = i from ite_eq_right h,show f.root i = i from ite_eq_right h]

theorem cover (i : I) : i ∈ f.block i := by
  by_cases h : i ∈ f.fresh <;> simp [block,children,root,h]

theorem same {i j : I} (hj : j ∈ f.block i) : f.block j = f.block i := by
  have h : f.root j = f.root i := by
    rcases mem_insert.mp hj with e|e
    · rw [e,f.root_idem]
    · obtain ⟨hf,hp⟩ := mem_filter.mp e
      exact (show f.root j = f.parent j from ite_eq_left hf).trans hp
  unfold block
  rw [h]

theorem disjoint {i j : I} (h : f.block i ≠ f.block j) :
    Disjoint (f.block i) (f.block j) := by
  exact Finset.disjoint_left.mpr fun _ hi hj => h ((f.same hi).symm.trans (f.same hj))

def act (x : Bits I) : Bits I := fun i =>
  if i ∈ f.old then toggle (marks (f.children i) x) (x i) else x i

theorem fixed (x : Bits I) {i : I} (hi : i ∈ f.fresh) : f.act x i = x i :=
  ite_eq_right (Finset.disjoint_right.mp f.split hi)

theorem twice (x : Bits I) : f.act (f.act x) = x := by
  funext i
  have e : marks (f.children i) (f.act x) = marks (f.children i) x := by
    exact prod_congr rfl fun j h => congrArg sign (f.fixed x (mem_filter.mp h).1)
  by_cases h : i ∈ f.old
  · change (if i ∈ f.old then toggle (marks (f.children i) (f.act x)) (f.act x i)
      else f.act x i) = x i
    rw [ite_eq_left h,e]
    simp [act,h,toggle_twice]
  · simp [act,h]

def gate : Equiv.Perm (Bits I) := Function.Involutive.toPerm f.act f.twice

theorem transport (x : Bits I) :
    marks f.old (f.gate x) = marks (f.old ∪ f.fresh) x := by
  calc
    marks f.old (f.gate x) =
        ∏ i ∈ f.old, (sign (x i) * marks (f.children i) x) := by
      refine prod_congr rfl fun i hi => ?_
      change sign (f.act x i) = _
      rw [act,ite_eq_left hi,toggle_sign]
    _ = _ := by
      rw [prod_mul_distrib]
      unfold marks children
      rw [prod_fiberwise_of_maps_to f.home,prod_union f.split]

theorem inverse_read (x : Bits I) :
    marks (f.old ∪ f.fresh) (f.gate x) = marks f.old x := by
  rw [← f.transport]
  exact congrArg (marks f.old) (f.twice x)

theorem local_action (i : I) (x y : Bits I) (h : view (f.block i) x = view (f.block i) y) :
    view (f.block i) (f.act x) = view (f.block i) (f.act y) := by
  have e (j : I) (hj : j ∈ f.block i) : x j = y j := congrFun h ⟨j,hj⟩
  funext j
  change f.act x j.val = f.act y j.val
  by_cases hj : j.val ∈ f.old
  · have he : marks (f.children j.val) x = marks (f.children j.val) y := by
      refine prod_congr rfl fun k hk => congrArg sign (e k ?_)
      rw [← f.same j.property,block,f.old_root hj]
      exact mem_insert_of_mem hk
    simp only [act,ite_eq_left hj,he,e j.val j.property]
  · simp only [act,ite_eq_right hj,e j.val j.property]

theorem local_perm (i : I) :
    ∃ g : Equiv.Perm (Bits (f.block i)), ∀ x, view (f.block i) (f.gate x) =
      g (view (f.block i) x) := by
  let fill : Bits (f.block i) → Bits I := fun y j =>
    if h : j ∈ f.block i then y ⟨j,h⟩ else false
  have hfill (y) : view (f.block i) (fill y) = y := by
    funext j
    simp [view,fill,j.property]
  let g := fun y => view (f.block i) (f.act (fill y))
  have hg (x) : g (view (f.block i) x) = view (f.block i) (f.act x) :=
    f.local_action i _ x (hfill _)
  have gg : Function.Involutive g := by
    intro y
    change g (view (f.block i) (f.act (fill y))) = y
    rw [hg,f.twice,hfill]
  exact ⟨Function.Involutive.toPerm g gg,fun x => (hg x).symm⟩

end Fan

variable [DecidableEq I]

theorem assignment {S U : Finset I} {c : ℕ} (h : Disjoint S U)
    (hc : U.card ≤ S.card*c) :
    ∃ f : Fan I, f.old = S ∧ f.fresh = U ∧ ∀ i, (f.children i).card ≤ c := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card U ≤ Fintype.card (S × Fin c) by simpa using hc)
  let a := fun i : I => if hi : i ∈ U then (e ⟨i,hi⟩).1.val else i
  have ha (i : I) (hi : i ∈ U) : a i = (e ⟨i,hi⟩).1.val := dite_eq_left hi
  let f : Fan I := ⟨S,U,h,a,fun i hi => (ha i hi).symm ▸ (e ⟨i,hi⟩).1.property⟩
  refine ⟨f,rfl,rfl,fun i => ?_⟩
  let src (j : f.children i) : U := ⟨j.val,(mem_filter.mp j.property).1⟩
  let port (j : f.children i) : Fin c := (e (src j)).2
  have hp (j : f.children i) : (e (src j)).1.val = i :=
    (ha j.val (src j).property).symm.trans (mem_filter.mp j.property).2
  have inj : Function.Injective port := by
    intro j k he
    have eq : src j = src k :=
      e.injective (Prod.ext (Subtype.ext ((hp j).trans (hp k).symm)) he)
    exact Subtype.ext (congrArg (fun r : U => r.val) eq)
  simpa using Fintype.card_le_of_injective port inj

end Abilitesophi.Wiring
