import Circulation
import Concentration
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Positivity

/-! Finite laws, entropy in bits, and the exact cost of a bounded fibre.
The argument handles empty fibres and laws assigning zero to some addresses. -/
noncomputable section
namespace Abilitesophi.Projection
open Finset Real Circulation Concentration
open scoped Classical

structure Law (A : Type) [Fintype A] where
  p : A → ℝ
  pos : ∀ x, 0 ≤ p x
  total : ∑ x, p x = 1

section Maps
variable {A B C : Type} [Fintype A] [Fintype B] [Fintype C]

def cell (f : A → B) (b : B) := univ.filter (fun x => f x = b)

omit [Fintype B] in
theorem agg_sum (f : A → B) (r : A → ℝ) (b : B) :
    aggregate f r b = ∑ a ∈ cell f b, r a := by
  simp [aggregate,cell,sum_filter]

def push (P : Law A) (f : A → B) : Law B where
  p := aggregate f P.p
  pos b := by rw [agg_sum]; exact sum_nonneg fun a _ => P.pos a
  total := by
    simp only [agg_sum,cell]
    exact (sum_fiberwise univ f P.p).trans P.total

theorem law_ext {P Q : Law A} (h : ∀ x, P.p x = Q.p x) : P = Q := by
  cases P
  cases Q
  simp only at h
  congr
  exact funext h

theorem push_comp (P : Law A) (f : A → B) (g : B → C) :
    push (push P f) g = push P (g ∘ f) :=
  law_ext (congrFun (aggregate_comp f g P.p))

theorem push_id (P : Law A) : push P id = P := by
  apply law_ext
  intro x
  change aggregate id P.p x = _
  rw [agg_sum]
  have h : cell (id : A → A) x = {x} := by ext a; simp [cell]
  rw [h,sum_singleton]

def H (P : Law A) : ℝ := (∑ a, atom (P.p a)) / log 2

theorem tangent {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    atom x ≤ y - x - x * log y := by
  unfold atom
  rcases hx.eq_or_lt with h|h
  · rw [← h]; simpa using hy.le
  have t := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos hy h)) h.le
  rw [log_div hy.ne' h.ne',mul_sub x (y/x),mul_div_cancel₀ _ h.ne'] at t
  linarith

theorem cell_bounds (P : Law A) (s : Finset A) {M : ℝ}
    (hM : 0 < M) (hc : (s.card:ℝ) ≤ M) :
    let w := ∑ a ∈ s, P.p a
    atom w ≤ ∑ a ∈ s, atom (P.p a) ∧
    ∑ a ∈ s, atom (P.p a) ≤ atom w + w * log M := by
  intro w
  have hw : 0 ≤ w := sum_nonneg (fun a _ => P.pos a)
  have hle (a : A) (ha : a ∈ s) : P.p a ≤ w :=
    single_le_sum (fun b _ => P.pos b) ha
  constructor
  · calc
      atom w = ∑ a ∈ s, -(P.p a * log w) := by
        rw [sum_neg_distrib,← sum_mul]; rfl
      _ ≤ _ := by
        apply sum_le_sum
        intro a ha
        unfold atom
        rcases (P.pos a).eq_or_lt with h|h
        · rw [← h]; simp
        exact neg_le_neg (mul_le_mul_of_nonneg_left (log_le_log h (hle a ha)) h.le)
  · rcases hw.eq_or_lt with h|h
    · have z : ∀ a ∈ s, atom (P.p a) = 0 := by
        intro a ha
        have e := le_antisymm ((hle a ha).trans h.ge) (P.pos a)
        simp [e,atom]
      rw [sum_eq_zero z,← h]
      simp [atom]
    have hp := div_pos h hM
    calc
      _ ≤ ∑ a ∈ s, (w/M - P.p a - P.p a * log (w/M)) :=
        sum_le_sum (fun a _ => tangent (P.pos a) hp)
      _ = s.card * (w/M) - w - w * log (w/M) := by
        rw [sum_sub_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,← sum_mul]
      _ ≤ _ := by
        have h1 := mul_le_mul_of_nonneg_right hc hp.le
        rw [mul_div_cancel₀ _ hM.ne'] at h1
        rw [log_div h.ne' hM.ne']
        unfold atom
        linarith

theorem bounded_loss (P : Law A) (f : A → B) {M : ℝ}
    (hM : 0 < M) (hc : ∀ b, ((cell f b).card:ℝ) ≤ M) :
    H (push P f) ≤ H P ∧ H P ≤ H (push P f) + log M / log 2 := by
  have hl := log_pos (by norm_num : (1:ℝ) < 2)
  have h b := cell_bounds P (cell f b) hM (hc b)
  have total : ∑ b, ∑ a ∈ cell f b, atom (P.p a) = ∑ a, atom (P.p a) :=
    sum_fiberwise univ f (fun a => atom (P.p a))
  have eq (b : B) : (push P f).p b = ∑ a ∈ cell f b, P.p a := agg_sum _ _ _
  unfold H
  rw [← total,← add_div]
  constructor
  · apply div_le_div_of_nonneg_right _ hl.le
    simp only [eq]
    exact sum_le_sum fun b _ => (h b).1
  · apply div_le_div_of_nonneg_right _ hl.le
    have g := sum_le_sum (s := univ) fun b _ => (h b).2
    simp only [← eq,sum_add_distrib,← sum_mul,(push P f).total,one_mul] at g
    exact g

theorem deterministic (P : Law A) (f : A → B) : H (push P f) ≤ H P := by
  apply (bounded_loss P f (M := Fintype.card A + 1) (by positivity) ?_).1
  intro b
  exact_mod_cast (card_le_univ (cell f b)).trans (Nat.le_succ _)

theorem bijective (P : Law A) (F : A ≃ B) : H (push P F) = H P := by
  apply le_antisymm (deterministic _ _)
  have h := deterministic (push P F) F.symm
  rw [push_comp,show F.symm ∘ F = id by funext a; simp,push_id] at h
  exact h
end Maps

section Words
variable {I : Type} [Fintype I] [DecidableEq I]
abbrev Bits (J : Type) := J → Bool

def view (S : Finset I) (x : Bits I) : Bits S := fun i => x i.val

/-- Fix a reading. The free word lives on the complement of the selected wires. -/
def completion (S : Finset I) (b : Bits S) :
    {x : Bits I // view S x = b} ≃ Bits (↑(Sᶜ) : Type) where
  toFun x := view Sᶜ x.val
  invFun t := ⟨fun i => if h : i ∈ S then b ⟨i,h⟩ else t ⟨i,mem_compl.mpr h⟩,by
    funext i
    simp [view,i.property]⟩
  left_inv x := by
    apply Subtype.ext
    funext i
    by_cases h : i ∈ S
    · simpa [view,h] using (congrFun x.property ⟨i,h⟩).symm
    · simp [view,h]
  right_inv t := by
    funext i
    simp [view,mem_compl.mp i.property]

theorem extensions (S : Finset I) (b : Bits S) :
    (cell (view S) b).card = 2^(Fintype.card I-S.card) := by
  have h := Fintype.card_congr (completion S b)
  rw [Fintype.card_subtype,Fintype.card_fun,Fintype.card_coe,card_compl,
    Fintype.card_bool] at h
  rw [← h]
  congr 1
  ext x
  simp [cell]

theorem count_ones {A B : Type} [Fintype A] (f : A → B) (b : B) :
    aggregate f (fun _ => (1:ℝ)) b = (cell f b).card := by
  rw [agg_sum,sum_const,nsmul_eq_mul,mul_one]

theorem perm_count (F : Bits I ≃ Bits I) :
    aggregate F (fun _ => (1:ℝ)) = fun _ => 1 := by
  funext y
  have h : cell F y = {F.symm y} := by
    ext x
    simp [cell,F.eq_symm_apply]
  rw [count_ones,h,card_singleton,Nat.cast_one]

theorem uniform_view (F : Bits I ≃ Bits I) (S : Finset I) :
    aggregate (view S ∘ F) (fun _ => (1:ℝ)) =
      fun _ => (2:ℝ)^(Fintype.card I-S.card) := by
  rw [← aggregate_comp,perm_count]
  funext b
  rw [count_ones,extensions]
  push_cast
  rfl

def Recovers (F : Bits I ≃ Bits I) (S T : Finset I) (g : Bits T → Bits S) :=
  ∀ x, g (view T (F x)) = view S x

/-- Measure a fibre first by its complete words, then by its readings on T. -/
theorem readout_count {F : Bits I ≃ Bits I} {S T : Finset I}
    {g : Bits T → Bits S} (h : Recovers F S T g) (b : Bits S) :
    ((cell g b).card:ℝ) = (2:ℝ)^T.card / (2:ℝ)^S.card := by
  have e : g ∘ (view T ∘ F) = view S := funext h
  have n := congrFun (aggregate_comp (view T ∘ F) g (fun _ => (1:ℝ))) b
  rw [e,uniform_view,agg_sum,sum_const,nsmul_eq_mul,count_ones,extensions] at n
  push_cast at n
  have hs := card_le_univ S
  have ht := card_le_univ T
  apply (eq_div_iff (by positivity)).mpr
  apply mul_right_cancel₀ (by positivity : (2:ℝ)^(Fintype.card I-T.card) ≠ 0)
  rw [mul_right_comm,n,← pow_add,← pow_add,Nat.sub_add_cancel hs,
    Nat.add_sub_of_le ht]

theorem balanced {F : Bits I ≃ Bits I} {S T : Finset I}
    {g : Bits T → Bits S} (h : Recovers F S T g) :
    S.card ≤ T.card ∧ ∀ b, (cell g b).card = 2^(T.card-S.card) := by
  have le : S.card ≤ T.card := by
    let b : Bits S := fun _ => false
    have c := readout_count h b
    have p : 0 < ((cell g b).card:ℝ) := by rw [c]; positivity
    have pos : 0 < (cell g b).card := by exact_mod_cast p
    have one : (1:ℝ) ≤ (cell g b).card := by exact_mod_cast pos
    rw [c,le_div_iff₀ (by positivity),one_mul] at one
    exact (pow_le_pow_iff_right₀ (by norm_num : (1:ℝ)<2)).mp one
  refine ⟨le,fun b => ?_⟩
  have c := readout_count h b
  have e : ((cell g b).card:ℝ) = 2^(T.card-S.card) := by
    rw [c,div_eq_iff (by positivity),← pow_add,Nat.sub_add_cancel le]
  exact_mod_cast e

def deficit (P : Law (Bits I)) (S : Finset I) := (S.card:ℝ) - H (push P (view S))

theorem transport (P : Law (Bits I)) {F : Bits I ≃ Bits I} {S T : Finset I}
    {g : Bits T → Bits S} (h : Recovers F S T g) :
    deficit P S ≤ deficit (push P F) T := by
  have he := (bounded_loss (push (push P F) (view T)) g
    (by positivity : 0 < (2:ℝ)^T.card / (2:ℝ)^S.card) (fun b => (readout_count h b).le)).2
  have e : (g ∘ view T) ∘ F = view S := funext h
  rw [push_comp (push P F) (view T) g,push_comp P F (g ∘ view T), e,
    log_div (by positivity) (by positivity),log_pow,log_pow,← sub_mul,
    mul_div_cancel_right₀ _ (log_pos (by norm_num : (1:ℝ)<2)).ne'] at he
  unfold deficit
  linarith

theorem nested (P : Law (Bits I)) {S T : Finset I} (h : S ⊆ T) :
    deficit P S ≤ deficit P T ∧ deficit P T ≤ deficit P S + ((T.card:ℝ)-S.card) := by
  let g : Bits T → Bits S := fun x i => x ⟨i.val,h i.property⟩
  have r : Recovers (Equiv.refl (Bits I)) S T g := fun _ => rfl
  have u := transport P r
  change deficit P S ≤ deficit (push P id) T at u
  rw [push_id] at u
  refine ⟨u,?_⟩
  have m := deterministic (push P (view T)) g
  rw [push_comp,show g ∘ view T = view S from rfl] at m
  unfold deficit
  linarith
end Words

section Profiles
variable {I : Type} [Fintype I] [DecidableEq I]

def choices (I : Type) [Fintype I] (k : ℕ) :=
  (univ : Finset (Finset I)).filter fun S => S.card ≤ k

theorem available (I : Type) [Fintype I] (k : ℕ) : (choices I k).Nonempty :=
  ⟨∅,by simp [choices]⟩

def D (P : Law (Bits I)) (k : ℕ) := (choices I k).sup' (available I k) (deficit P)

theorem at_most (P : Law (Bits I)) {S : Finset I} {k : ℕ} (h : S.card ≤ k) :
    deficit P S ≤ D P k := le_sup' _ (show S ∈ choices I k by simp [choices,h])

theorem maximizing (P : Law (Bits I)) (k : ℕ) :
    ∃ S : Finset I, S.card ≤ k ∧ D P k = deficit P S := by
  obtain ⟨S,h,e⟩ := exists_mem_eq_sup' (available I k) (deficit P)
  exact ⟨S,(mem_filter.mp h).2,e⟩

theorem exact_size (P : Law (Bits I)) {k : ℕ} (h : k ≤ Fintype.card I) :
    ∃ S : Finset I, S.card = k ∧ D P k = deficit P S := by
  obtain ⟨S,hs,e⟩ := maximizing P k
  obtain ⟨T,hST,_,ht⟩ := exists_subsuperset_card_eq (subset_univ S) hs (by simpa using h)
  exact ⟨T,ht,le_antisymm (e.le.trans (nested P hST).1) (at_most P ht.le)⟩

theorem increasing (P : Law (Bits I)) : Monotone (D P) := by
  intro j k hj
  obtain ⟨S,hs,e⟩ := maximizing P j
  exact e.le.trans (at_most P (hs.trans hj))

theorem one_wire (P : Law (Bits I)) (k : ℕ) :
    0 ≤ D P (k+1) - D P k ∧ D P (k+1) - D P k ≤ 1 := by
  refine ⟨sub_nonneg.mpr (increasing P (Nat.le_succ k)),?_⟩
  obtain ⟨S,hs,e⟩ := maximizing P (k+1)
  by_cases h : S.card ≤ k
  · linarith [at_most P h]
  have hk : k ≤ S.card := by omega
  obtain ⟨T,hT,ht⟩ := exists_subset_card_eq hk
  have hm : (S.card:ℝ) ≤ T.card + 1 := by exact_mod_cast (show S.card ≤ T.card+1 by omega)
  linarith [(nested P hT).2,at_most P ht.le]

def Spread (F : Bits I ≃ Bits I) (m : ℕ) :=
  ∀ S : Finset I, ∃ T : Finset I, T.card ≤ S.card*m ∧ ∃ g, Recovers F S T g

def Local (F : Bits I ≃ Bits I) (b : ℕ) :=
  ∀ i : I, ∃ T : Finset I, T.card ≤ b ∧ ∃ g : Bits T → Bool, ∀ x, g (view T (F x)) = x i

omit [Fintype I] in
theorem local_spread {F : Bits I ≃ Bits I} {b : ℕ} (h : Local F b) : Spread F b := by
  let T := fun i => (h i).choose
  have t i : (T i).card ≤ b ∧ ∃ g : Bits (T i) → Bool, ∀ x, g (view (T i) (F x)) = x i :=
    (h i).choose_spec
  intro S
  let U := S.biUnion T
  have sub (i : S) (j : ↥(T i.val)) : j.val ∈ U :=
    mem_biUnion.mpr ⟨i.val,i.property,j.property⟩
  refine ⟨U,?_,fun y i => (t i.val).2.choose (fun j => y ⟨j.val,sub i j⟩),?_⟩
  · calc
      U.card ≤ ∑ i ∈ S, (T i).card := card_biUnion_le
      _ ≤ ∑ _ ∈ S, b := sum_le_sum (fun i _ => (t i).1)
      _ = _ := by simp
  · intro x
    funext i
    exact (t i.val).2.choose_spec x

omit [Fintype I] [DecidableEq I] in
theorem compose {F G : Bits I ≃ Bits I} {m n : ℕ} (a : Spread F m) (b : Spread G n) :
    Spread (F.trans G) (m*n) := by
  intro S
  obtain ⟨T,ht,g,hg⟩ := a S
  obtain ⟨U,hu,f,hf⟩ := b T
  refine ⟨U,hu.trans (by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ ht),g ∘ f,?_⟩
  intro x
  change g (f (view U (G (F x)))) = _
  rw [hf,hg x]

theorem spread_profile (P : Law (Bits I)) {F : Bits I ≃ Bits I} {m : ℕ}
    (h : Spread F m) (k : ℕ) :
    D P k ≤ D (push P F) (min (Fintype.card I) (k*m)) := by
  obtain ⟨S,hs,e⟩ := maximizing P k
  obtain ⟨T,ht,g,hg⟩ := h S
  exact e.le.trans ((transport P hg).trans
    (at_most _ (le_min (card_le_univ T) (ht.trans (Nat.mul_le_mul_right _ hs)))))
end Profiles

section Wiring
variable {I : Type}

/-- Every wire belongs to a block of at most b ports on which the turn is a
permutation. Disjoint gates satisfy this condition with singleton idle blocks.
Only the local permutation property is used in the proof. -/
def Layer (F : Bits I ≃ Bits I) (b : ℕ) :=
  ∀ i : I, ∃ S : Finset I, i ∈ S ∧ S.card ≤ b ∧
    ∃ g : Bits S ≃ Bits S, ∀ x, view S (F x) = g (view S x)

theorem layer_local {F : Bits I ≃ Bits I} {b : ℕ} (h : Layer F b) : Local F b := by
  intro i
  obtain ⟨S,hi,hs,g,e⟩ := h i
  refine ⟨S,hs,fun y => g.symm y ⟨i,hi⟩,?_⟩
  intro x
  change g.symm (view S (F x)) ⟨i,hi⟩ = _
  rw [e,Equiv.symm_apply_apply]
  rfl

theorem layer_reverse {F : Bits I ≃ Bits I} {b : ℕ} (h : Layer F b) : Layer F.symm b := by
  intro i
  obtain ⟨S,hi,hs,g,e⟩ := h i
  refine ⟨S,hi,hs,g.symm,?_⟩
  intro y
  rw [Equiv.eq_symm_apply,← e,Equiv.apply_symm_apply]

inductive Layers (b : ℕ) : ℕ → (Bits I ≃ Bits I) → Prop
  | idle : Layers b 0 (Equiv.refl _)
  | append {t : ℕ} {F G : Bits I ≃ Bits I} :
      Layers b t F → Layer G b → Layers b (t+1) (F.trans G)

theorem spread_id : Spread (Equiv.refl (Bits I)) 1 :=
  fun S => ⟨S,by simp,id,fun _ => rfl⟩

variable [DecidableEq I]
theorem layers_spread {F : Bits I ≃ Bits I} {b t : ℕ} (h : Layers b t F) :
    Spread F (b^t) ∧ Spread F.symm (b^t) := by
  induction h with
  | idle => rw [pow_zero]; exact ⟨spread_id,spread_id⟩
  | append _ h ih =>
    rw [pow_succ]
    refine ⟨compose ih.1 (local_spread (layer_local h)),?_⟩
    rw [Nat.mul_comm]
    exact compose (local_spread (layer_local (layer_reverse h))) ih.2

variable [Fintype I]

theorem undo (P : Law (Bits I)) (F : Bits I ≃ Bits I) :
    push (push P F) F.symm = P := by
  rw [push_comp,show F.symm ∘ F = id by funext x; simp,push_id]

theorem profile_transport (P : Law (Bits I)) {F : Bits I ≃ Bits I} {b t : ℕ}
    (h : Layers b t F) (k : ℕ) :
    let u := min (Fintype.card I) (k*b^t)
    D P k ≤ D (push P F) u ∧ D (push P F) k ≤ D P u := by
  obtain ⟨l,r⟩ := layers_spread h
  have back := spread_profile (push P F) r k
  rw [undo] at back
  exact ⟨spread_profile P l k,back⟩

theorem no_wires (P : Law (Bits I)) : D P 0 = 0 := by
  obtain ⟨S,h,e⟩ := exact_size P (Nat.zero_le _)
  have z : S = ∅ := card_eq_zero.mp h
  subst S
  let a : Bits (∅ : Finset I) := fun _ => false
  have u (x : Bits I) : view ∅ x = a := by
    funext i
    exact False.elim (notMem_empty _ i.property)
  have w : (push P (view ∅)).p a = 1 := by
    change aggregate (view ∅) P.p a = 1
    simpa [aggregate,u] using P.total
  have v : ∀ y : Bits (∅ : Finset I), y = a := by
    intro y
    funext i
    exact False.elim (notMem_empty _ i.property)
  have all (y : Bits (∅ : Finset I)) : atom ((push P (view ∅)).p y) = 0 := by
    rw [v y,w]
    simp [atom]
  rw [e]
  simp [deficit,H,all]

theorem endpoint (P : Law (Bits I)) :
    D P (Fintype.card I) = (Fintype.card I:ℝ) - H P := by
  let e : Bits I ≃ Bits (univ : Finset I) :=
    ⟨view univ, fun x i => x ⟨i,mem_univ _⟩,fun _ => rfl,fun _ => rfl⟩
  obtain ⟨S,h,eq⟩ := exact_size P (le_refl (Fintype.card I))
  have su : S = univ := eq_of_subset_of_card_le (subset_univ S) (by rw [card_univ,h])
  subst S
  rw [eq,deficit,card_univ]
  exact congrArg (fun z => (Fintype.card I:ℝ) - z) (bijective P e)

def Δ (P : Law (Bits I)) := D P (Fintype.card I)

theorem invariant (P : Law (Bits I)) (F : Bits I ≃ Bits I) : Δ (push P F) = Δ P := by
  rw [Δ,Δ,endpoint,endpoint,bijective]

theorem reached (P : Law (Bits I)) {q : ℝ} (h : q ≤ Δ P) : ∃ k, q ≤ D P k :=
  ⟨Fintype.card I,h⟩

def radius (P : Law (Bits I)) {q : ℝ} (h : q ≤ Δ P) : ℕ := Nat.find (reached P h)

theorem radius_le (P : Law (Bits I)) {q : ℝ} (h : q ≤ Δ P) (k : ℕ) :
    radius P h ≤ k ↔ q ≤ D P k := by
  constructor
  · intro hk
    exact (Nat.find_spec (reached P h)).trans (increasing P hk)
  · exact Nat.find_min' (reached P h)

theorem threshold_transport (P : Law (Bits I)) {F : Bits I ≃ Bits I} {b t : ℕ}
    (l : Layers b t F) {q : ℝ} (h : q ≤ Δ P) :
    let h' : q ≤ Δ (push P F) := by rw [invariant]; exact h
    radius P h ≤ radius (push P F) h' * b^t ∧
    radius (push P F) h' ≤ min (Fintype.card I) (radius P h * b^t) := by
  intro h'
  constructor
  · apply le_trans _ (min_le_right (Fintype.card I) _)
    rw [radius_le]
    exact (Nat.find_spec (reached _ h')).trans (profile_transport P l _).2
  · rw [radius_le]
    exact (Nat.find_spec (reached _ h)).trans (profile_transport P l _).1
end Wiring

section Area
variable {I : Type} [DecidableEq I] [Fintype I]

def area (P : Law (Bits I)) (n : ℕ) := ∑ j ∈ range n, (Δ P - D P j)
def mean (P : Law (Bits I)) := area P (Fintype.card I) / Δ P

theorem at_top (P : Law (Bits I)) (k : ℕ) : D P k ≤ Δ P := by
  obtain ⟨S,_,e⟩ := maximizing P k
  exact e.le.trans (at_most P (card_le_univ S))

theorem mean_bound (P : Law (Bits I)) (pos : 0 < Δ P) :
    mean P ≤ (Fintype.card I:ℝ) := by
  apply (div_le_iff₀ pos).mpr
  calc
    _ ≤ ∑ _ ∈ range (Fintype.card I), Δ P := by
      apply sum_le_sum
      intro j _
      exact sub_le_self _ ((no_wires P).symm.le.trans (increasing P (Nat.zero_le j)))
    _ = _ := by rw [sum_const,nsmul_eq_mul,card_range]

/-- Group the exit readings in consecutive blocks of width m. The initial
reading in each block already exhibits the corresponding entrance deficit. -/
theorem area_block (P : Law (Bits I)) {F : Bits I ≃ Bits I} {m : ℕ}
    (h : Spread F m) (n : ℕ) :
    area (push P F) (n*m) ≤ m * area P n := by
  induction n with
  | zero => simp [area]
  | succ n ih =>
    have c : ∑ j ∈ range m, (Δ (push P F) - D (push P F) (n*m+j)) ≤ m * (Δ P - D P n) := by
      calc
        _ ≤ ∑ _ ∈ range m, (Δ P - D P n) := by
          apply sum_le_sum
          intro j _
          rw [invariant]
          apply sub_le_sub_left
          exact (spread_profile P h n).trans (increasing _ ((min_le_right _ _).trans
            (Nat.le_add_right _ _)))
        _ = _ := by rw [sum_const,nsmul_eq_mul,card_range]
    unfold area at ih ⊢
    rw [Nat.succ_mul,sum_range_add,sum_range_succ,mul_add]
    exact add_le_add ih c

theorem mean_spread (P : Law (Bits I)) {F : Bits I ≃ Bits I} {m : ℕ}
    (hp : 0 < Δ P) (hm : 1 ≤ m) (h : Spread F m) :
    mean (push P F) ≤ (m:ℝ) * mean P := by
  unfold mean
  rw [invariant,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ hp.le
  refine le_trans ?_ (area_block P h (Fintype.card I))
  apply sum_le_sum_of_subset_of_nonneg
  · exact range_mono (Nat.le_mul_of_pos_right _ hm)
  · intro j _ _
    exact sub_nonneg.mpr (at_top _ j)

theorem mean_transport (P : Law (Bits I)) {F : Bits I ≃ Bits I} {b t : ℕ}
    (h : Layers b t F) (hb : 1 ≤ b) (hp : 0 < Δ P) :
    mean P ≤ (b:ℝ)^t * mean (push P F) ∧
    mean (push P F) ≤ min (Fintype.card I:ℝ) ((b:ℝ)^t * mean P) := by
  have hp' : 0 < Δ (push P F) := by rw [invariant]; exact hp
  have hm : 1 ≤ b^t := Nat.one_le_pow t b hb
  obtain ⟨l,r⟩ := layers_spread h
  have fw := mean_spread P hp hm l
  have bw := mean_spread (push P F) hp' hm r
  rw [undo] at bw
  push_cast at fw bw
  exact ⟨bw,le_min (mean_bound _ hp') fw⟩
/-- The interval of thresholds at rank k+1 has precisely these endpoints. -/
theorem threshold_cell (P : Law (Bits I)) {q : ℝ} (h : q ≤ Δ P) (k : ℕ) :
    radius P h = k+1 ↔ D P k < q ∧ q ≤ D P (k+1) := by
  rw [← not_le,← radius_le P h,← radius_le P h]
  omega

theorem area_telescope (P : Law (Bits I)) (n : ℕ) :
    area P n = (∑ k ∈ range n, ((k:ℝ)+1) * (D P (k+1)-D P k)) +
      n * (Δ P - D P n) := by
  induction n with
  | zero => simp [area]
  | succ n ih =>
    unfold area at ih ⊢
    rw [sum_range_succ,ih,sum_range_succ]
    push_cast
    ring

/-- Exact sum of the widths of the threshold intervals times their ranks. -/
theorem mean_ranks (P : Law (Bits I)) :
    mean P = (∑ k ∈ range (Fintype.card I),
      ((k:ℝ)+1) * (D P (k+1)-D P k)) / Δ P := by
  rw [mean,area_telescope]
  simp [Δ]

def Hyper (P : Law (Bits I)) (F : Bits I ≃ Bits I) : Prop :=
  (∀ k, D (push P F) k ≤ D P k) ∧
  ∃ k < Fintype.card I, D (push P F) k < D P k

theorem ranks_outward (P : Law (Bits I)) {F : Bits I ≃ Bits I} (h : Hyper P F)
    {q : ℝ} (hq : q ≤ Δ P) (hy : q ≤ Δ (push P F)) :
    radius P hq ≤ radius (push P F) hy := by
  rw [radius_le]
  exact (Nat.find_spec (reached _ hy)).trans (h.1 _)

theorem mean_increases (P : Law (Bits I)) {F : Bits I ≃ Bits I} (h : Hyper P F)
    (hp : 0 < Δ P) : mean P < mean (push P F) := by
  rw [mean,mean,invariant]
  apply div_lt_div_of_pos_right _ hp
  apply sum_lt_sum
  · intro j _
    rw [invariant]
    exact sub_le_sub_left (h.1 j) _
  · obtain ⟨j,hj,lt⟩ := h.2
    refine ⟨j,mem_range.mpr hj,?_⟩
    rw [invariant]
    exact sub_lt_sub_left lt _

end Area

end Abilitesophi.Projection
