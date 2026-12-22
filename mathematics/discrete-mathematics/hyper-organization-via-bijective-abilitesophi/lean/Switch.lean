import Dual

/-! Two unconditional calls for each coherent branch of the doubled oracle. -/
noncomputable section
namespace Abilitesophi.Plain
open Circuit Heavy Double Bridge
variable {A L : Type} [Fintype A] [Fintype L]

def straight (M : Machine A L) : Prop :=
  ∀ j, (∀ i, M.control j i = Mode.forward) ∨ (∀ i, M.control j i = Mode.reverse)

def before : Mode → Bool | .reverse => true | _ => false
def middle : Mode → Bool | .idle => false | _ => true
def after : Mode → Bool | .forward => true | _ => false

def flip (f : A → Bool) (p : A × L × L) := if f p.1 then (p.1,p.2.2,p.2.1) else p
def sw (f : A → Bool) : Gate (A × L × L) :=
  perm (Function.Involutive.toPerm (flip f) (by
    rintro ⟨a,i,j⟩
    cases h : f a <;> simp [flip,h]))

def sys (A L : Type) [Fintype A] [Fintype L] :
    State A (L × L) ≃ₗᵢ[ℂ] State (A × L) L := perm (Equiv.prodAssoc A L L)

def action (U : Gate L) (x : State A (L × L)) :=
  Circuit.query (second U) (fun _ => Mode.forward) x

theorem simulate (U : Gate L) (m : A → Mode) (x : State A (L × L)) :
    sw (after ∘ m) (action U (sw (middle ∘ m) (action U.symm (sw (before ∘ m) x)))) =
    Circuit.query (both U) m x := by
  have h (f : A → Bool) (v : State A (L × L)) (a : A) :
      row (sw f v) a = if f a then swap L (row v a) else row v a := by
    ext ⟨i,j⟩ : 1
    change v (flip f (a,i,j)) = _
    cases h : f a <;> simp [flip,h,row,swap,perm]
  have g (V : Gate L) (v : State A (L × L)) (a : A) :
      row (action V v) a = second V (row v a) := rfl
  ext ⟨a,i,j⟩ : 1
  suffices row (sw (after ∘ m)
      (action U (sw (middle ∘ m) (action U.symm (sw (before ∘ m) x))))) a =
      row (Circuit.query (both U) m x) a from congrArg (fun y : Space (L × L) => y (i,j)) this
  rw [h,g,h,g,h,query_row]
  simp only [Function.comp_apply]
  have hm : m a = Mode.forward ∨ m a = Mode.reverse ∨ m a = Mode.idle := by
    cases m a <;> simp
  rcases hm with he|he|he
  · simp only [he]
    rfl
  · simp only [he]
    rfl
  · simp only [he]
    exact (second U).apply_symm_apply (row x a)

variable (M : Machine A (L × L)) (q : ℕ)
def setup (j : ℕ) : Gate (A × L × L) :=
  if j < q then sw (before ∘ M.control j) else LinearIsometryEquiv.refl ℂ _

def direct : Machine (A × L) L where
  start := sys A L (setup M q 0 M.start)
  unit := by rw [LinearIsometryEquiv.norm_map,LinearIsometryEquiv.norm_map,M.unit]
  control n _ := if n%2 = 0 then Mode.reverse else Mode.forward
  gate n :=
    let j := n/2
    let f := if n%2 = 0 then sw (L:=L) (middle ∘ M.control j)
      else ((sw (after ∘ M.control j)).trans (M.gate j)).trans (setup M q (j+1))
    ((sys A L).symm.trans f).trans (sys A L)
  read p := M.read (p.1.1,p.1.2,p.2)

theorem paid : straight (direct M q) := by
  intro n
  by_cases h : n%2 = 0
  · exact Or.inr fun _ => ite_eq_left h
  · exact Or.inl fun _ => ite_eq_right h

theorem even (U : Gate L) (j : ℕ) (x : State A (L × L)) :
    layer (direct M q) U (2*j) (sys A L x) =
    sys A L (sw (middle ∘ M.control j) (action U.symm x)) := by
  have hc : (direct M q).control (2*j) = fun _ => Mode.reverse :=
    funext fun _ => ite_eq_left (by omega)
  have hg : (direct M q).gate (2*j) =
      ((sys A L).symm.trans (sw (middle ∘ M.control j))).trans (sys A L) := by
    simp [direct,show 2*j/2=j by omega]
  rw [layer,hc,hg]
  change sys A L (sw _ ((sys A L).symm (sys A L (action U.symm x)))) = _
  rw [LinearIsometryEquiv.symm_apply_apply]

theorem odd (U : Gate L) (j : ℕ) (x : State A (L × L)) :
    layer (direct M q) U (2*j+1) (sys A L x) =
    sys A L (setup M q (j+1) (M.gate j (sw (after ∘ M.control j) (action U x)))) := by
  have hc : (direct M q).control (2*j+1) = fun _ => Mode.forward :=
    funext fun _ => ite_eq_right (by omega)
  have hg : (direct M q).gate (2*j+1) =
      ((sys A L).symm.trans (((sw (after ∘ M.control j)).trans (M.gate j)).trans
        (setup M q (j+1)))).trans (sys A L) := by
    simp [direct,show (2*j+1)/2=j by omega,show (2*j+1)%2=1 by omega]
  rw [layer,hc,hg]
  change sys A L (setup M q (j+1) (M.gate j
    (sw _ ((sys A L).symm (sys A L (action U x)))))) = _
  rw [LinearIsometryEquiv.symm_apply_apply]

theorem transfer_run (U : Gate L) (j : ℕ) (hj : j ≤ q) :
    run (direct M q).start (layer (direct M q) U) (2*j) =
      sys A L (setup M q j (run M.start (layer M (both U)) j)) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have e : setup M q j = sw (before ∘ M.control j) := ite_eq_left hj
    rw [Nat.mul_succ,run,run,ih (by omega),e,even,odd,simulate,run]
    rfl

theorem transfer_success (U : Gate L) (s ε : ℝ) :
    success (direct M q) U (2*q) s ε ↔ success M (both U) q s ε := by
  have e : setup M q q = LinearIsometryEquiv.refl ℂ _ := ite_eq_right (lt_irrefl _)
  have h (x : State A (L × L)) (B : Set ℝ) :
      (born (direct M q).read).amp B (sys A L x) = (born M.read).amp B x :=
    (sys A L).norm_map (restrictOutput M.read B x)
  unfold success accurate
  rw [transfer_run M q U q le_rfl,e,h]
  rfl

end Abilitesophi.Plain
