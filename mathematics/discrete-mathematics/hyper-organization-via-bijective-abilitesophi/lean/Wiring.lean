import WiringFan

/-! Exact support depths for disjoint reversible layers. The lower bounds
allow arbitrary within-block permutations. The attaining gates are XORs.
Labels use arbitrary finite sets, with the endpoint of a line indexed by zero. -/
noncomputable section
namespace Abilitesophi.Wiring
open Finset Projection
variable {I : Type} {b t : ℕ} {R : I → I → Prop}
  {F G : Equiv.Perm (Bits I)}

structure Panel (b : ℕ) (R : I → I → Prop) (F : Equiv.Perm (Bits I)) where
  cell : I → Finset I
  cover : ∀ i, i ∈ cell i
  separate : ∀ i j, cell i ≠ cell j → Disjoint (cell i) (cell j)
  arity : ∀ i, (cell i).card ≤ b
  near : ∀ i, ∀ j ∈ cell i, R i j
  gates : ∀ i, ∃ g : Equiv.Perm (Bits (cell i)), ∀ x, view (cell i) (F x) = g (view (cell i) x)

theorem Panel.layer (p : Panel b R F) : Layer F b :=
  fun i => ⟨p.cell i,p.cover i,p.arity i,p.gates i⟩

def Panel.rev (p : Panel b R F) : Panel b R F.symm where
  cell := p.cell
  cover := p.cover
  separate := p.separate
  arity := p.arity
  near := p.near
  gates i := by
    obtain ⟨g,h⟩ := p.gates i
    exact ⟨g.symm,fun y => by rw [Equiv.eq_symm_apply,← h,Equiv.apply_symm_apply]⟩

inductive Schedule (b : ℕ) (R : I → I → Prop) : ℕ → Equiv.Perm (Bits I) → Prop
  | idle : Schedule b R 0 (Equiv.refl _)
  | step {t : ℕ} {F G : Equiv.Perm (Bits I)} :
      Schedule b R t F → Panel b R G → Schedule b R (t+1) (F.trans G)

theorem Schedule.layers (h : Schedule b R t F) : Layers b t F := by
  induction h with
  | idle => exact .idle
  | step _ p ih => exact .append ih p.layer

theorem Schedule.join {u : ℕ} (a : Schedule b R t F) (h : Schedule b R u G) :
    Schedule b R (t+u) (F.trans G) := by
  induction h with
  | idle => exact a
  | step _ p ih =>
    have z := Schedule.step ih p
    exact z

theorem Schedule.rev (h : Schedule b R t F) : Schedule b R t F.symm := by
  induction h with
  | idle => exact .idle
  | @step t F G _ p ih =>
    rw [Nat.add_comm]
    exact Schedule.join (t:=1) (F:=G.symm) (.step .idle p.rev) ih

def Encodes (F : Equiv.Perm (Bits I)) (i : I) (M : Finset I) :=
  ∀ x, marks M (F x) = sign (x i)

theorem Encodes.read {i : I} {M : Finset I} (h : Encodes F i M) (y : Bits I) :
    sign (F.symm y i) = marks M y := by
  rw [← h,Equiv.apply_symm_apply]

/-- Pushing either parity weight through a permutation recovers the marked law. -/
theorem Encodes.law {i : I} {M : Finset I} (h : Encodes F i M)
    (c α : ℝ) (y : Bits I) :
    c * (1 + α * sign (F.symm y i)) = c * (1 + α * marks M y) := by
  rw [h.read]

theorem marked_subset {M T : Finset I}
    (h : ∀ x y, view T x = view T y → marks M x = marks M y) : M ⊆ T := by
  classical
  intro i hi
  by_contra ht
  let x : Bits I := fun _ => false
  let y : Bits I := fun j => decide (j = i)
  have e : view T x = view T y := by
    funext j
    have hn : j.val ≠ i := by rintro rfl; exact ht j.property
    simp [x,y,view,hn]
  have a : marks M x = 1 := by simp [marks,sign,x]
  have z : marks M y = -1 := by
    unfold marks
    rw [prod_eq_single_of_mem i hi]
    · simp [sign,y]
    · intro j _ hj
      simp [sign,y,hj]
  have d := h x y e
  rw [a,z] at d
  norm_num at d

theorem necessary [DecidableEq I] {i : I} {M : Finset I}
    (w : Layers b t F) (h : Encodes F i M) : M.card ≤ b^t := by
  obtain ⟨T,ht,g,hg⟩ := (layers_spread w).1 {i}
  have sub : M ⊆ T := by
    apply marked_subset
    intro x y e
    have k (z : Bits I) : g (view T z) = view {i} (F.symm z) := by
      simpa only [Equiv.apply_symm_apply] using hg (F.symm z)
    rw [← h.read,← h.read]
    exact congrArg sign (congrFun ((k x).symm.trans ((congrArg g e).trans (k y))) ⟨i,by simp⟩)
  exact (card_le_card sub).trans (by simpa using ht)

variable [DecidableEq I]

def Fan.panel (f : Fan I) (hb : 1 ≤ b) (hc : ∀ i, (f.children i).card ≤ b-1)
    (hn : ∀ i, ∀ j ∈ f.block i, R i j) : Panel b R f.gate where
  cell := f.block
  cover := f.cover
  separate _ _ := f.disjoint
  arity i := by
    apply (card_insert_le (f.root i) (f.children (f.root i))).trans
    have h := hc (f.root i)
    omega
  near := hn
  gates := f.local_perm

def any (_ _ : I) : Prop := True

theorem grow (hb : 1 < b) {S M : Finset I} (h : S ⊆ M) :
    ∃ f : Fan I, f.old = S ∧ f.old ∪ f.fresh ⊆ M ∧
      (f.old ∪ f.fresh).card = min M.card (S.card*b) ∧
      ∀ i, (f.children i).card ≤ b-1 := by
  let k := min (M.card-S.card) (S.card*(b-1))
  have kl : k ≤ (M \ S).card := by
    rw [card_sdiff_of_subset h]
    exact min_le_left _ _
  obtain ⟨U,hu,ku⟩ := exists_subset_card_eq kl
  have hd : Disjoint S U := disjoint_left.mpr fun _ hi hU => (mem_sdiff.mp (hu hU)).2 hi
  obtain ⟨f,fo,ff,hc⟩ := assignment (c:=b-1) hd (ku.le.trans (min_le_right _ _))
  refine ⟨f,fo,?_,?_,hc⟩
  · rw [fo,ff]
    exact union_subset h (fun _ hj => (mem_sdiff.mp (hu hj)).1)
  · rw [fo,ff,card_union_of_disjoint hd,ku]
    have h1 := card_le_card h
    have h2 : S.card*(b-1)+S.card = S.card*b := by
      rw [← Nat.mul_succ,show (b-1).succ = b by omega]
    unfold k
    omega

theorem attain (hb : 1 < b) {M : Finset I} {i : I} (hi : i ∈ M) (t : ℕ) :
    ∃ (F : Equiv.Perm (Bits I)) (S : Finset I),
      Schedule b any t F ∧ S ⊆ M ∧ i ∈ S ∧ S.card = min M.card (b^t) ∧ Encodes F i S := by
  induction t with
  | zero =>
    have hp : 0 < M.card := card_pos.mpr ⟨i,hi⟩
    exact ⟨_,{i},.idle,singleton_subset_iff.mpr hi,by simp,by rw [card_singleton,pow_zero,min_eq_right (show 1 ≤ M.card from hp)],
      fun x => by simp [marks]⟩
  | succ t ih =>
    obtain ⟨F,S,hw,sub,hs,sz,h⟩ := ih
    obtain ⟨f,fo,hsub,n,hc⟩ := grow hb sub
    refine ⟨F.trans f.gate,f.old ∪ f.fresh,
      .step hw (f.panel hb.le hc (fun _ _ _ => trivial)),hsub,?_,?_,?_⟩
    · exact mem_union_left _ (fo.symm ▸ hs)
    · rw [n,sz,pow_succ]
      rcases le_total M.card (b^t) with h'|h'
      · have m : M.card ≤ M.card*b := Nat.le_mul_of_pos_right _ (by omega)
        rw [min_eq_left h',min_eq_left m,min_eq_left (m.trans (Nat.mul_le_mul_right b h'))]
      · rw [min_eq_right h']
    · intro x
      rw [Equiv.trans_apply,f.inverse_read,fo,h x]

theorem depth (hb : 1 < b) {M : Finset I} {i : I} (hi : i ∈ M) :
    (∃ F : Equiv.Perm (Bits I), Schedule b any t F ∧ Encodes F i M) ↔
      Nat.clog b M.card ≤ t := by
  rw [Nat.clog_le_iff_le_pow hb]
  constructor
  · rintro ⟨F,hw,h⟩
    exact necessary hw.layers h
  · intro enough
    obtain ⟨F,S,hw,sub,_,sz,h⟩ := attain hb hi t
    have e := eq_of_subset_of_card_le sub (by rw [sz,min_eq_left enough])
    exact ⟨F,hw,e ▸ h⟩


section Endpoint
variable {n : ℕ}
abbrev Site (n : ℕ) := Fin (n+1)
def adjacent (i j : Site n) := i.val ≤ j.val+1 ∧ j.val ≤ i.val+1

theorem undo_prefix {P : Equiv.Perm (Bits (Site n))}
    (w : Schedule 2 adjacent t P) (k : ℕ) (x y : Bits (Site n))
    (h : ∀ i : Site n, i.val ≤ k+t → x i = y i) :
    ∀ i : Site n, i.val ≤ k → P.symm x i = P.symm y i := by
  induction w generalizing x y with
  | idle => exact h
  | @step t F G _ p ih =>
    apply ih (G.symm x) (G.symm y)
    intro i hi
    obtain ⟨g,e⟩ := p.rev.gates i
    have v : view (p.rev.cell i) x = view (p.rev.cell i) y := by
      funext j
      have hj := (p.rev.near i j.val j.property).2
      exact h j.val (by omega)
    have z : view (p.rev.cell i) (G.symm x) = view (p.rev.cell i) (G.symm y) := by
      rw [e,e,v]
    exact congrFun z ⟨i,p.rev.cover i⟩

theorem line_bound {P : Equiv.Perm (Bits (Site n))} {M : Finset (Site n)}
    (w : Schedule 2 adjacent t P) (h : Encodes P 0 M) :
    M ⊆ Iic (⟨min t n, by omega⟩ : Site n) := by
  apply marked_subset
  intro x y e
  rw [← h.read,← h.read]
  apply congrArg sign
  refine undo_prefix w 0 x y ?_ 0 le_rfl
  intro i hi
  exact congrFun e ⟨i,mem_Iic.mpr (show i.val ≤ min t n by omega)⟩

def joinPair (i j : Site n) (h : j.val = i.val + 1) : Fan (Site n) where
  old := Iic i
  fresh := {j}
  split := by
    apply Finset.disjoint_left.mpr
    intro a ha hb
    rw [mem_singleton] at hb
    have e := mem_Iic.mp ha
    simp only [Fin.le_def,Fin.ext_iff] at e hb
    omega
  parent _ := i
  home _ _ := mem_Iic.mpr le_rfl

theorem pair_marks (i j : Site n) (h : j.val = i.val + 1) :
    (joinPair i j h).old ∪ (joinPair i j h).fresh = Iic j := by
  ext k
  change k ∈ Iic i ∪ ({j} : Finset (Site n)) ↔ _
  simp only [mem_union,mem_singleton,mem_Iic,Fin.le_def,Fin.ext_iff]
  omega

theorem pair_near (i j : Site n) (h : j.val = i.val + 1)
    (k : Site n) (l : Site n) (hl : l ∈ (joinPair i j h).block k) : adjacent k l := by
  have hr (a : Site n) : (joinPair i j h).root a = if a = j then i else a := by
    simp [Fan.root,joinPair]
  have he : (joinPair i j h).root l = (joinPair i j h).root k := by
    rcases mem_insert.mp hl with e|e
    · rw [e,Fan.root_idem]
    · obtain ⟨hm,he⟩ := mem_filter.mp e
      rw [Fan.root,ite_eq_left hm]
      exact he
  rw [hr,hr] at he
  unfold adjacent
  split_ifs at he <;> simp only [Fin.ext_iff] at * <;> omega

def nearby (i j : Site n) (h : j.val = i.val + 1) :
    Panel 2 adjacent (joinPair i j h).gate := by
  refine (joinPair i j h).panel (by decide) ?_ (pair_near i j h)
  intro k
  exact (card_filter_le _ _).trans (by simp [joinPair])

theorem line_exact (a : ℕ) (ha : a ≤ n) :
    ∃ P : Equiv.Perm (Bits (Site n)), Schedule 2 adjacent a P ∧
      Encodes P 0 (Iic (⟨a,by omega⟩ : Site n)) := by
  induction a with
  | zero =>
    have e : Iic (⟨0,by omega⟩ : Site n) = {0} := by
      ext i
      simp only [mem_Iic,mem_singleton,Fin.ext_iff,Fin.le_def,Fin.val_zero]
      omega
    rw [e]
    exact ⟨_,.idle,fun x => by simp [marks]⟩
  | succ a ih =>
    obtain ⟨P,w,h⟩ := ih (by omega)
    let i : Site n := ⟨a,by omega⟩
    let j : Site n := ⟨a+1,by omega⟩
    let f := joinPair i j rfl
    refine ⟨P.trans f.gate,.step w (nearby i j rfl),?_⟩
    intro x
    change marks (Iic j) (f.gate (P x)) = _
    rw [← pair_marks i j rfl]
    exact (f.inverse_read (P x)).trans (h x)

def idlePanel (n : ℕ) : Panel 2 adjacent (Equiv.refl (Bits (Site n))) where
  cell i := {i}
  cover _ := mem_singleton_self _
  separate i j h := Finset.disjoint_singleton.mpr (fun e => h (congrArg (fun z => ({z} : Finset (Site n))) e))
  arity _ := by simp
  near i j h := by
    have e := mem_singleton.mp h
    rw [e]
    exact ⟨Nat.le_succ _,Nat.le_succ _⟩
  gates _ := ⟨Equiv.refl _,fun _ => rfl⟩

theorem line_depth (i : Site n) :
    (∃ P : Equiv.Perm (Bits (Site n)), Schedule 2 adjacent t P ∧ Encodes P 0 (Iic i)) ↔
    i.val ≤ t := by
  constructor
  · rintro ⟨P,w,h⟩
    have z := mem_Iic.mp (line_bound w h (mem_Iic.mpr (le_refl i)))
    change i.val ≤ min t n at z
    omega
  · intro enough
    obtain ⟨P,w,h⟩ := line_exact (n:=n) i.val (by omega)
    suffices ∀ k, Schedule 2 adjacent (i.val + k) P by
      exact ⟨P,by simpa only [Nat.add_sub_of_le enough] using this (t-i.val),h⟩
    intro k
    induction k with
    | zero => exact w
    | succ k ih =>
      have z := Schedule.step ih (idlePanel n)
      exact z

theorem line_at_time (n t : ℕ) :
    ∃ (P : Equiv.Perm (Bits (Site n))) (M : Finset (Site n)),
      Schedule 2 adjacent t P ∧ Encodes P 0 M ∧ M.card = min (n+1) (t+1) := by
  let i : Site n := ⟨min t n,by omega⟩
  obtain ⟨P,w,h⟩ := (line_depth (t:=t) i).mpr (min_le_left _ _)
  exact ⟨P,Iic i,w,h,by rw [Fin.card_Iic]; unfold i; simp; omega⟩

end Endpoint

end Abilitesophi.Wiring
