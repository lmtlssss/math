import Walk
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Pi.Interval
import Mathlib.Data.Int.Interval

/-!
# Finite propagation and the large ring

In the line frame each right step contributes one to the coordinate.
The physical displacement at time t is twice this coordinate minus t.
Embedding the whole cone this way keeps the proof valid on even rings.
-/
noncomputable section
open scoped Classical
namespace Thread
variable {ι : Type} {d : ℕ}

def nearLine (D : ℕ) (x : ι → ℤ) : Prop :=
  ∀ i j, |2 * (x i - x j)| ≤ (D : ℤ)

def nearRing (D : ℕ) (x : ι → ZMod d) : Prop :=
  ∀ i j, ∃ a : ℤ, |a| ≤ (D : ℤ) ∧ (a : ZMod d) = x i - x j

def inBox (t : ℕ) (x : ι → ℤ) : Prop := ∀ i, 0 ≤ x i ∧ x i ≤ (t : ℤ)

def embed (b : ZMod d) (t : ℕ) (x : ι → ℤ) (i : ι) : ZMod d :=
  b + ((2 * x i - (t : ℤ) : ℤ) : ZMod d)

private theorem embed_sub (b : ZMod d) (t : ℕ) (x : ι → ℤ) (i j : ι) :
    embed b t x i - embed b t x j = ((2 * (x i - x j) : ℤ) : ZMod d) := by
  simp only [embed, Int.cast_sub, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast]
  ring

private theorem embed_back (b : ZMod d) (t : ℕ) (x : ι → ℤ) (c : ι → Bool) :
    (fun i => embed b (t+1) x i - jump (c i)) = embed b t (back x c) := by
  funext i
  cases h : c i <;> simp [embed, jump, back, h] <;> ring

private theorem embed_move (b : ZMod d) (t : ℕ) (x : ι → ℤ) (c : ι → Bool) :
    (fun i => embed b t x i + jump (c i)) = embed b (t+1) (move x c) := by
  funext i
  cases h : c i <;> simp [embed, jump, move, h] <;> ring

private theorem small_cast {u v : ℤ} (he : (u : ZMod d) = (v : ZMod d))
    (hl : |u - v| < (d : ℤ)) : u = v := by
  have aux {a : ℤ} (ha : (a : ZMod d) = 0) (hp : 0 ≤ a) (hb : a < (d : ℤ)) : a = 0 := by
    have h := (ZMod.intCast_eq_intCast_iff' a 0 d).mp (by simpa using ha)
    rwa [Int.emod_eq_of_lt hp hb, Int.zero_emod] at h
  rw [abs_lt] at hl
  rcases le_total u v with h|h
  · have := aux (a := v-u) (by simp [he]) (by omega) (by omega)
    omega
  · have := aux (a := u-v) (by simp [he]) (by omega) (by omega)
    omega

private theorem embed_eq (b : ZMod d) (t : ℕ) {u v : ℤ}
    (hl : |2 * (u - v)| < (d : ℤ)) :
    (b + ((2 * u - (t : ℤ) : ℤ) : ZMod d) = b + ((2 * v - (t : ℤ) : ℤ) : ZMod d)) ↔
    u = v := by
  constructor
  · intro he
    have hh := small_cast (add_left_cancel he) (by
      rw [show (2*u - (t : ℤ)) - (2*v - (t : ℤ)) = 2*(u-v) by ring]
      exact hl)
    omega
  · rintro rfl
    rfl

theorem embed_inj (b : ZMod d) {t : ℕ} (hd : 4*t+2 < d) {x y : ι → ℤ}
    (hx : inBox t x) (hy : inBox t y) (h : embed b t x = embed b t y) : x = y := by
  funext i
  have := hx i
  have := hy i
  exact (embed_eq b t (u := x i) (v := y i) (by rw [abs_lt]; omega)).mp (congrFun h i)

theorem near_embed (b : ZMod d) {t : ℕ} (hd : 4*t+2 < d) (D : ℕ) {x : ι → ℤ}
    (hx : inBox t x) : nearRing D (embed b t x) ↔ nearLine D x := by
  constructor
  · intro h i j
    obtain ⟨a,ha,he⟩ := h i j
    rw [embed_sub] at he
    have hi := hx i
    have hj := hx j
    by_cases hD : 2 * t ≤ D
    · rw [abs_le]
      omega
    · have hh := small_cast he (by rw [abs_le] at ha; rw [abs_lt]; omega)
      rwa [← hh]
  · exact fun h i j => ⟨_, h i j, (embed_sub b t x i j).symm⟩

variable [Fintype ι] [DecidableEq ι]

theorem line_support (C : (ι → ℤ) → ((ι → Bool) → ℂ) → (ι → Bool) → ℂ)
    (h0 : ∀ x, C x 0 = 0) (b : Bool) (t : ℕ) {x : ι → ℤ} {c : ι → Bool}
    (h : evolve hop C (startAt ι (0 : ℤ) b) t x c ≠ 0) : inBox t x := by
  induction t generalizing x c with
  | zero =>
    have hx : x = (fun _ => (0 : ℤ)) := by
      by_contra hx
      simp [evolve,startAt,hx] at h
    simp [inBox,hx]
  | succ t ih =>
    let y := back x c
    have hn : ∃ e, evolve hop C (startAt ι (0 : ℤ) b) t y e ≠ 0 := by
      by_contra! hn
      have hz : evolve hop C (startAt ι (0 : ℤ) b) t y = 0 := funext hn
      change C y (evolve hop C (startAt ι (0 : ℤ) b) t y) c ≠ 0 at h
      rw [hz, h0] at h
      exact h rfl
    obtain ⟨e,he⟩ := hn
    intro i
    have := ih he i
    cases hci : c i <;> simp [y, back, hci] at this <;> omega

theorem ring_support (C : (ι → ZMod d) → ((ι → Bool) → ℂ) → (ι → Bool) → ℂ)
    (h0 : ∀ x, C x 0 = 0) (a : ZMod d) (b : Bool) (t : ℕ) {x : ι → ZMod d} {c : ι → Bool}
    (h : evolve jump C (startAt ι a b) t x c ≠ 0) :
    ∃ y, inBox t y ∧ embed a t y = x := by
  induction t generalizing x c with
  | zero =>
    have hx : x = (fun _ => a) := by
      by_contra hx
      simp [evolve,startAt,hx] at h
    exact ⟨0,by simp [inBox],by ext i; simp [embed,hx]⟩
  | succ t ih =>
    let y := fun i => x i - jump (c i)
    have hn : ∃ e, evolve jump C (startAt ι a b) t y e ≠ 0 := by
      by_contra! hn
      have hz : evolve jump C (startAt ι a b) t y = 0 := funext hn
      change C y (evolve jump C (startAt ι a b) t y) c ≠ 0 at h
      rw [hz, h0] at h
      exact h rfl
    obtain ⟨e,he⟩ := hn
    obtain ⟨z,hz,hy⟩ := ih he
    refine ⟨move z c, ?_, ?_⟩
    · intro i
      have := hz i
      cases hci : c i <;> simp [move, hci] <;> omega
    · rw [← embed_move,hy]
      ext i
      simp [y]

/-- The induction follows the entire backward cone. In particular, it
    covers off-support histories and all returns after separation. -/
theorem evolve_embedding
    (C₁ : (ι → ℤ) → ((ι → Bool) → ℂ) → (ι → Bool) → ℂ)
    (C₂ : (ι → ZMod d) → ((ι → Bool) → ℂ) → (ι → Bool) → ℂ)
    (he : ∀ x y, (∀ i j, x i = x j ↔ y i = y j) → C₁ x = C₂ y)
    (a : ZMod d) (b : Bool) (T : ℕ) (hd : 4*T+2 < d) (t : ℕ)
    {x : ι → ℤ} (hx : ∀ i, (t : ℤ) - T ≤ x i ∧ x i ≤ (T : ℤ)) :
    evolve jump C₂ (startAt ι a b) t (embed a t x) =
    evolve hop C₁ (startAt ι (0 : ℤ) b) t x := by
  induction t generalizing x with
  | zero =>
    have hi : (embed a 0 x = (fun _ => a)) ↔ x = (fun _ => (0 : ℤ)) := by
      constructor
      · intro h
        funext i
        have := hx i
        apply (embed_eq a 0 (u := x i) (v := 0) (by rw [abs_lt]; omega)).mp
        simpa only [embed, mul_zero, Nat.cast_zero, sub_zero, Int.cast_zero, add_zero]
          using congrFun h i
      · rintro rfl
        funext i
        simp [embed]
    funext c
    simp [evolve, startAt, hi]
  | succ t ih =>
    funext c
    have hy (i) : (t : ℤ) - T ≤ back x c i ∧ back x c i ≤ (T : ℤ) := by
      have := hx i
      cases hci : c i <;> simp [back,hci] <;> omega
    have hc : C₁ (back x c) = C₂ (embed a t (back x c)) := by
      apply he
      intro i j
      have hi := hy i
      have hj := hy j
      exact (embed_eq a t (u := back x c i) (v := back x c j)
        (by rw [abs_lt]; omega)).symm
    simp only [evolve, embed_back, ih hy]
    exact congrFun (congrFun hc.symm _) _

/-- The bounded diameter probability on sufficiently large rings equals
    the line probability exactly, at every finite time. -/
theorem ring_line [NeZero d]
    (C₁ : (ι → ℤ) → ((ι → Bool) → ℂ) → (ι → Bool) → ℂ)
    (C₂ : (ι → ZMod d) → ((ι → Bool) → ℂ) → (ι → Bool) → ℂ)
    (h0 : ∀ x, C₁ x 0 = 0) (h0R : ∀ y, C₂ y 0 = 0)
    (he : ∀ x y, (∀ i j, x i = x j ↔ y i = y j) → C₁ x = C₂ y)
    (b : ZMod d) (c : Bool) (D t : ℕ) (hd : 4*t+2 < d) :
    (∑ p : (ι → ZMod d) × (ι → Bool),
      if nearRing D p.1 then ‖evolve jump C₂ (startAt ι b c) t p.1 p.2‖^2 else 0) =
    ∑' p : (ι → ℤ) × (ι → Bool),
      if nearLine D p.1 then ‖evolve hop C₁ (startAt ι (0 : ℤ) c) t p.1 p.2‖^2 else 0 := by
  let F (p : (ι → ZMod d) × (ι → Bool)) : ℝ :=
    if nearRing D p.1 then ‖evolve jump C₂ (startAt ι b c) t p.1 p.2‖^2 else 0
  let G (p : (ι → ℤ) × (ι → Bool)) : ℝ :=
    if nearLine D p.1 then ‖evolve hop C₁ (startAt ι (0 : ℤ) c) t p.1 p.2‖^2 else 0
  let E (p : (ι → ℤ) × (ι → Bool)) := (embed b t p.1, p.2)
  have hp {p : (ι → ℤ) × (ι → Bool)} (h : p ∈ Function.support G) : inBox t p.1 := by
    apply line_support C₁ h0 c t (c := p.2)
    intro hz
    simp [Function.mem_support,G,hz] at h
  have heq (p : (ι → ℤ) × (ι → Bool)) (h : inBox t p.1) : F (E p) = G p := by
    have hc (i) : (t : ℤ) - t ≤ p.1 i ∧ p.1 i ≤ (t : ℤ) := by simpa using h i
    simp only [F, E, G, near_embed b hd D h, evolve_embedding C₁ C₂ he b c t hd t hc]
  change (∑ p, F p) = ∑' p, G p
  rw [← show (∑' p, F p) = ∑ p, F p from tsum_fintype F]
  apply tsum_eq_tsum_of_ne_zero_bij (f := F) (g := G) (fun p => E p.val)
  · intro p q h
    apply Subtype.ext
    have hx : (E p.val).1 = (E q.val).1 := congrArg Prod.fst h
    have hc : (E p.val).2 = (E q.val).2 := congrArg Prod.snd h
    exact Prod.ext (embed_inj b hd (hp p.property) (hp q.property) hx) hc
  · intro p h
    have hn : evolve jump C₂ (startAt ι b c) t p.1 p.2 ≠ 0 := by
      intro hz
      simp [Function.mem_support,F,hz] at h
    obtain ⟨x,hx,hp'⟩ := ring_support C₂ h0R b c t hn
    have hv : E (x,p.2) = p := Prod.ext hp' rfl
    have hm : (x,p.2) ∈ Function.support G := by
      rw [Function.mem_support, ← heq (x,p.2) hx, hv]
      exact h
    exact ⟨⟨_,hm⟩,hv⟩
  · intro p
    exact heq p.val (hp p.property)


open Filter Topology

private def patterns (i : ι) (D : ℕ) : Set ((ι → ℤ) × (ι → Bool)) :=
  {p | p.1 i = 0 ∧ nearLine D p.1}

private theorem patterns_finite (i : ι) (D : ℕ) : (patterns i D).Finite := by
  let S : Set (ι → ℤ) := Set.Icc (fun _ => -(D : ℤ)) (fun _ => (D : ℤ))
  have hs : S.Finite := Set.finite_Icc _ _
  have hc : (Set.univ : Set (ι → Bool)).Finite := Set.finite_univ
  apply (hs.prod hc).subset
  intro p hp
  have hx := hp.1
  have hn := hp.2
  refine ⟨⟨?_, ?_⟩, Set.mem_univ _⟩
  · intro j
    have := abs_le.mp (hn j i)
    change -(D : ℤ) ≤ p.1 j
    omega
  · intro j
    have := abs_le.mp (hn j i)
    change p.1 j ≤ (D : ℤ)
    omega

private def spread (i : ι) (D : ℕ) (p : ↥(patterns i D) × ℤ) :=
  (tr p.1.val.1 p.2, p.1.val.2)

omit [Fintype ι] [DecidableEq ι] in
private theorem spread_inj (i : ι) (D : ℕ) : Function.Injective (spread i D) := by
  rintro ⟨p,a⟩ ⟨q,b⟩ heq
  change (tr p.val.1 a,p.val.2) = (tr q.val.1 b,q.val.2) at heq
  obtain ⟨hx,hc⟩ := Prod.mk.inj heq
  have ha := congrFun hx i
  have hp : p.val.1 i = 0 := p.property.1
  have hq : q.val.1 i = 0 := q.property.1
  simp [tr,hp,hq] at ha
  subst b
  have hpq : p = q := by
    apply Subtype.ext
    refine Prod.ext ?_ hc
    funext j
    simpa [tr] using congrFun hx j
  rw [hpq]

private def cutMass (f : (ι → ℤ) → (ι → Bool) → ℂ) (D : ℕ)
    (p : (ι → ℤ) × (ι → Bool)) : ℝ :=
  if nearLine D p.1 then ‖f p.1 p.2‖ ^ 2 else 0

omit [Fintype ι] [DecidableEq ι] in
private theorem spread_covers (i : ι) (D : ℕ) (f : (ι → ℤ) → (ι → Bool) → ℂ) :
    Function.support (cutMass f D) ⊆ Set.range (spread i D) := by
  rintro ⟨x,c⟩ hp
  have hn : nearLine D x := by
    by_contra h'
    simp [cutMass,Function.mem_support,h'] at hp
  let y := tr x (-(x i))
  have hn' : nearLine D y := by
    intro j k
    simpa [y,tr] using hn j k
  have hmem : (y,c) ∈ patterns i D := ⟨by change y i = 0; simp [y, tr],hn'⟩
  refine ⟨(⟨(y,c),hmem⟩, x i),?_⟩
  change (tr y (x i),c) = (x,c)
  simp [show tr y (x i) = x by funext j; simp [tr,y]]

omit [Fintype ι] [DecidableEq ι] in
private theorem pattern_total (i : ι) (D : ℕ) [Fintype ↥(patterns i D)]
    {f : (ι → ℤ) → (ι → Bool) → ℂ}
    (hf : (Function.support (Function.uncurry f)).Finite) :
    (∑' p, cutMass f D p) = ∑ p : ↥(patterns i D), mass f p.val.1 p.val.2 := by
  have hsum : Summable (cutMass f D) := by
    apply summable_of_hasFiniteSupport
    apply hf.subset
    intro p hp
    change f p.1 p.2 ≠ 0
    intro hz
    simp [cutMass, Function.mem_support, hz] at hp
  have he := spread_inj i D
  rw [← he.tsum_eq (spread_covers i D f)]
  change (∑' p, (cutMass f D ∘ spread i D) p) = _
  rw [(hsum.comp_injective he).tsum_prod, tsum_fintype]
  refine Finset.sum_congr rfl fun p _ => ?_
  apply tsum_congr
  intro a
  have hn : nearLine D (tr p.val.1 a) := by
    intro j k
    simpa [tr] using p.property.2 j k
  simp [cutMass,spread,hn]

/-- A diameter cutoff leaves finitely many patterns modulo translation.
    Anchor a fixed label and sum the masses of these patterns. -/
theorem diameter_limit [Nonempty ι] {f : ℕ → (ι → ℤ) → (ι → Bool) → ℂ}
    (hf : ∀ t, (Function.support (Function.uncurry (f t))).Finite)
    (h : ∀ x c, Tendsto (fun t => mass (f t) x c) atTop (𝓝 0)) (D : ℕ) :
    Tendsto (fun t => ∑' p : (ι → ℤ) × (ι → Bool),
      if nearLine D p.1 then ‖f t p.1 p.2‖ ^ 2 else 0) atTop (𝓝 0) := by
  let i : ι := Classical.arbitrary ι
  let _ : Fintype ↥(patterns i D) := (patterns_finite i D).fintype
  have ht := tendsto_finsetSum (a := fun _ : ↥(patterns i D) => (0 : ℝ)) Finset.univ
    (f := fun (p : ↥(patterns i D)) (t : ℕ) => mass (f t) p.val.1 p.val.2)
    (fun p _ => h p.val.1 p.val.2)
  change Tendsto (fun t => ∑' p, cutMass (f t) D p) atTop (𝓝 0)
  simpa only [fun t => pattern_total i D (hf t), Finset.sum_const_zero] using ht

end Thread
