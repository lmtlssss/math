import Walk
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Outgoing flux across a fixed relative separation

Use the event that the leftmost walker is alone, points left and
is at least B steps from a given second walker. The collision preserves
the total probability of this event. A shift can only increase it.
Any incoming configuration with a right mover at distance B has just
entered this event. All its translates are bounded together by one
increment of the same bounded monotone sequence.
-/
noncomputable section
open Filter Topology
namespace Thread.Flow
variable {ι : Type} [Fintype ι] [DecidableEq ι]

private def inward (x : ι → ℤ) (i : ι) (b : Bool) : Prop :=
  ∀ k, k ≠ i → if b then x i < x k else x k < x i

omit [Fintype ι] [DecidableEq ι] in
private theorem inward_single {x : ι → ℤ} {i : ι} {b : Bool}
    (h : inward x i b) : ∀ k, x k = x i → k = i := by
  intro k hk
  by_contra hne
  specialize h k hne
  cases b <;> simp [hk] at h

omit [Fintype ι] [DecidableEq ι] in
private theorem inward_back {x : ι → ℤ} {c : ι → Bool} {i : ι} {b : Bool}
    (h : inward x i b) (hc : c i = b) : inward (back x c) i b := by
  intro k hk
  specialize h k hk
  cases b <;> cases hkc : c k <;> simp [back, hc, hkc] at * <;> omega

private theorem singleton_zero (u : Flow ι) (t : ℕ) {x : ι → ℤ} {c : ι → Bool}
    {i : ι} {b : Bool} (hs : ∀ k, x k = x i → k = i) (hc : c i = b)
    (h : ∀ d : ι → Bool, d i = b → u.f t x d = 0) : u.g t x c = 0 := by
  have hw := u.singleton t x i hs b
  have hs0 : (∑ d : ι → Bool, if d i = b then ‖u.f t x d‖ ^ 2 else (0 : ℝ)) = 0 := by
    apply Finset.sum_eq_zero
    intro d _
    by_cases hd : d i = b
    · simp [h d hd]
    · simp [hd]
  rw [hs0] at hw
  have hnn (d : ι → Bool) (_ : d ∈ Finset.univ) :
      0 ≤ if d i = b then ‖u.g t x d‖ ^ 2 else (0 : ℝ) := by
    split <;> positivity
  have hz := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hw c (Finset.mem_univ _)
  simpa [hc] using hz

private theorem inward_zero (u : Flow ι) (t : ℕ) {x : ι → ℤ} {c : ι → Bool} {i j : ι}
    {b : Bool} (hne : j ≠ i) (hi : inward x i b) (hc : c i = b) : u.f t x c = 0 := by
  induction t generalizing x c with
  | zero =>
    by_contra h
    specialize hi j hne
    cases b <;> simp [u.init x c h] at hi
  | succ t ih =>
    have h' := inward_back hi hc
    have he := u.step t (back x c) c
    rw [move_back] at he
    rw [he]
    exact u.singleton_zero t (inward_single h') hc (fun d hd => ih h' hd)

theorem noRight (u : Flow ι) (t : ℕ) {x : ι → ℤ} {c : ι → Bool} {i j : ι}
    (hne : j ≠ i) (hi : ∀ k, k ≠ i → x i < x k) (hc : c i = true) : u.f t x c = 0 :=
  u.inward_zero t hne (by simpa [inward] using hi) hc

theorem noLeft (u : Flow ι) (t : ℕ) {x : ι → ℤ} {c : ι → Bool} {i j : ι}
    (hne : j ≠ i) (hi : ∀ k, k ≠ i → x k < x i) (hc : c i = false) : u.f t x c = 0 :=
  u.inward_zero t hne (by simpa [inward] using hi) hc

private theorem inward_mass (u : Flow ι) (t : ℕ) {x : ι → ℤ} {c : ι → Bool} {i j : ι}
    {b : Bool} (hne : j ≠ i) (hi : inward x i b) (hc : c i = b) :
    mass (u.f t) x c = 0 ∧ mass (u.g t) x c = 0 := by
  have ha : ∀ a, inward (tr x a) i b := by
    intro a k hk
    specialize hi k hk
    cases b <;> simpa [tr] using hi
  have hf (a : ℤ) := u.inward_zero t hne (ha a) hc
  have hg (a : ℤ) := u.singleton_zero t (inward_single (ha a)) hc
      (fun d hd => u.inward_zero t hne (ha a) hd)
  simp [mass, hf, hg]

theorem noRightMass (u : Flow ι) (t : ℕ) {x : ι → ℤ} {c : ι → Bool} {i j : ι}
    (hne : j ≠ i) (hi : ∀ k, k ≠ i → x i < x k) (hc : c i = true) :
    mass (u.f t) x c = 0 ∧ mass (u.g t) x c = 0 :=
  u.inward_mass t hne (by simpa [inward] using hi) hc

theorem noLeftMass (u : Flow ι) (t : ℕ) {x : ι → ℤ} {c : ι → Bool} {i j : ι}
    (hne : j ≠ i) (hi : ∀ k, k ≠ i → x k < x i) (hc : c i = false) :
    mass (u.f t) x c = 0 ∧ mass (u.g t) x c = 0 :=
  u.inward_mass t hne (by simpa [inward] using hi) hc

private abbrev Site (ι : Type) := (ι → ℤ) × (ι → Bool)

private def shiftEquiv : Site ι ≃ Site ι where
  toFun p := (move p.1 p.2, p.2)
  invFun p := (back p.1 p.2, p.2)
  left_inv := by rintro ⟨x,c⟩; simp
  right_inv := by rintro ⟨x,c⟩; simp

private def far (i j : ι) (B : ℤ) (x : ι → ℤ) : Prop :=
  (∀ k, k ≠ i → x i < x k) ∧ B ≤ x j - x i

omit [Fintype ι] [DecidableEq ι] in
private theorem far_move {i j : ι} {B : ℤ} {x : ι → ℤ} {c : ι → Bool}
    (h : far i j B x) (hc : c i = false) : far i j B (move x c) := by
  obtain ⟨h,g⟩ := h
  constructor
  · intro k hk
    specialize h k hk
    cases he : c k <;> simp [move, hc, he] <;> omega
  · cases he : c j <;> simp [move, hc, he] <;> omega

open scoped Classical in
private def weight (i j : ι) (B : ℤ) (w : (ι → ℤ) → (ι → Bool) → ℂ) (p : Site ι) : ℝ :=
  if far i j B p.1 then (if p.2 i = false then ‖w p.1 p.2‖^2 else 0) else 0

omit [Fintype ι] [DecidableEq ι] in
private theorem weight_sum (i j : ι) (B : ℤ) {w : (ι → ℤ) → (ι → Bool) → ℂ}
    (hw : (Function.support (Function.uncurry w)).Finite) : Summable (weight i j B w) := by
  apply summable_of_hasFiniteSupport
  apply hw.subset
  intro p hp
  change w p.1 p.2 ≠ 0
  intro he
  simp [Function.mem_support, weight, he] at hp

private theorem weight_bound (u : Flow ι) (i j : ι) (B : ℤ) (t : ℕ) :
    (∑' p, weight i j B (u.f t) p) ≤ 1 := by
  refine le_trans ((weight_sum i j B (u.ff t)).tsum_le_tsum ?_ ?_) (u.bound t)
  · intro p
    unfold weight
    split
    · split <;> first | exact le_rfl | positivity
    · positivity
  · apply summable_of_hasFiniteSupport
    apply (u.ff t).subset
    intro p hp
    change u.f t p.1 p.2 ≠ 0
    intro he
    simp [Function.mem_support, he] at hp

private theorem weight_coin (u : Flow ι) (i j : ι) (B : ℤ) (t : ℕ) :
    (∑' p, weight i j B (u.g t) p) = ∑' p, weight i j B (u.f t) p := by
  rw [(weight_sum i j B (u.fg t)).tsum_prod, (weight_sum i j B (u.ff t)).tsum_prod]
  apply tsum_congr
  intro x
  by_cases h : far i j B x
  · have hs : ∀ k, x k = x i → k = i := by
      intro k hk
      by_contra hne
      have hl := h.1 k hne
      omega
    simpa only [tsum_fintype, weight, ite_eq_left h] using u.singleton t x i hs false
  · simp [weight,h]

private def gain (u : Flow ι) (i j : ι) (B : ℤ) (t : ℕ) (p : Site ι) : ℝ :=
  weight i j B (u.f (t+1)) (shiftEquiv p) - weight i j B (u.g t) p

private theorem gain_nonneg (u : Flow ι) (i j : ι) (B : ℤ) (t : ℕ) (p : Site ι) :
    0 ≤ u.gain i j B t p := by
  obtain ⟨x,c⟩ := p
  change 0 ≤ weight i j B (u.f (t+1)) (move x c,c) - weight i j B (u.g t) (x,c)
  by_cases hc : c i = false
  · by_cases h : far i j B x
    · simp [weight, h, hc, far_move h hc, u.step]
    · simp only [weight, h, hc, ite_false, ite_true, sub_zero]
      split <;> positivity
  · simp [weight,hc]

private theorem gain_sum (u : Flow ι) (i j : ι) (B : ℤ) (t : ℕ) :
    Summable (u.gain i j B t) :=
  ((weight_sum i j B (u.ff (t+1))).comp_injective shiftEquiv.injective).sub
    (weight_sum i j B (u.fg t))

private theorem gain_total (u : Flow ι) (i j : ι) (B : ℤ) (t : ℕ) :
    (∑' p, u.gain i j B t p) =
    (∑' p, weight i j B (u.f (t+1)) p) - ∑' p, weight i j B (u.f t) p := by
  unfold gain
  rw [← u.weight_coin i j B t, ← shiftEquiv.tsum_eq (weight i j B (u.f (t+1)))]
  exact ((weight_sum i j B (u.ff (t+1))).comp_injective shiftEquiv.injective).tsum_sub
    (weight_sum i j B (u.fg t))

private theorem gain_tendsto (u : Flow ι) (i j : ι) (B : ℤ) :
    Tendsto (fun t => ∑' p, u.gain i j B t p) atTop (𝓝 0) := by
  let v (t : ℕ) := ∑' p, weight i j B (u.f t) p
  have hm : Monotone v := by
    apply monotone_nat_of_le_succ
    intro t
    have h : 0 ≤ ∑' p, u.gain i j B t p := tsum_nonneg (u.gain_nonneg i j B t)
    rw [u.gain_total i j B t] at h
    exact sub_nonneg.mp h
  have hb : BddAbove (Set.range v) := ⟨1, by
    rintro _ ⟨t,rfl⟩
    exact u.weight_bound i j B t⟩
  have ht := tendsto_atTop_ciSup hm hb
  have hd := (ht.comp (tendsto_add_atTop_nat 1)).sub ht
  simpa only [sub_self, Function.comp_def, v, gain_total] using hd

/-- A configuration with an exposed left mover and any right mover
    lies in one fresh layer of the escaping mass. -/
theorem flux (u : Flow ι) {x : ι → ℤ} {c : ι → Bool} {i j : ι}
    (hi : ∀ k, k ≠ i → x i < x k) (hci : c i = false) (hcj : c j = true) :
    Tendsto (fun t => mass (u.f t) x c) atTop (𝓝 0) := by
  let B := x j - x i
  let e (a : ℤ) : Site ι := (back (tr x a) c, c)
  have hinj : Function.Injective e := by
    intro a b hab
    have h := congrArg (fun p : Site ι => p.1 i) hab
    simpa [e, back, tr] using h
  have he (a : ℤ) : far i j B (tr x a) := by
    constructor
    · intro k hk
      simpa [tr] using hi k hk
    · simp [tr, B]
  have ho (a : ℤ) : ¬far i j B (back (tr x a) c) := by
    intro h
    have h' := h.2
    simp [back, tr, B, hci, hcj] at h'
    omega
  have hs (t : ℕ) : mass (u.f (t+1)) x c ≤ ∑' p, u.gain i j B t p := by
    refine le_trans (le_of_eq ?_)
      (tsum_comp_le_tsum_of_inj (u.gain_sum i j B t) (u.gain_nonneg i j B t) hinj)
    apply tsum_congr
    intro a
    change ‖u.f (t+1) (tr x a) c‖ ^ 2 =
      weight i j B (u.f (t+1)) (move (back (tr x a) c) c,c) -
      weight i j B (u.g t) (back (tr x a) c,c)
    simp [weight, he a, ho a, hci]
  apply (tendsto_add_atTop_iff_nat 1).mp
  exact squeeze_zero (fun t => tsum_nonneg (fun _ => sq_nonneg _)) hs (u.gain_tendsto i j B)

private theorem shifted (u : Flow ι) (x : ι → ℤ) (c : ι → Bool)
    (h : Tendsto (fun t => mass (u.f t) (move x c) c) atTop (𝓝 0)) :
    Tendsto (fun t => mass (u.g t) x c) atTop (𝓝 0) := by
  simpa only [Function.comp_def, mass, tr_move, u.step] using h.comp (tendsto_add_atTop_nat 1)

/-- Every coin word containing a right mover vanishes at an exposed left site. -/
theorem lone (u : Flow ι) {x : ι → ℤ} {c : ι → Bool} {i j : ι}
    (hne : j ≠ i) (hi : ∀ k, k ≠ i → x i < x k) (hc : ∃ j, c j = true) :
    Tendsto (fun t => mass (u.f t) x c) atTop (𝓝 0) ∧
    Tendsto (fun t => mass (u.g t) x c) atTop (𝓝 0) := by
  cases hci : c i with
  | true =>
    have h := fun t => u.noRightMass t hne hi hci
    constructor
    · simpa only [fun t => (h t).1] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
    · simpa only [fun t => (h t).2] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
  | false =>
    obtain ⟨k,hk⟩ := hc
    refine ⟨u.flux hi hci hk, u.shifted x c (u.flux ?_ hci hk)⟩
    intro l hl
    specialize hi l hl
    cases he : c l <;> simp [move,hci,he] <;> omega

/-- An isolated rightmost walker cannot point left. -/
theorem rightLone (u : Flow ι) {x : ι → ℤ} {c : ι → Bool} {i j : ι}
    (hne : j ≠ i) (hi : ∀ k, k ≠ i → x k < x i) (hc : c i = false) :
    Tendsto (fun t => mass (u.f t) x c) atTop (𝓝 0) ∧
    Tendsto (fun t => mass (u.g t) x c) atTop (𝓝 0) := by
  have h := fun t => u.noLeftMass t hne hi hc
  constructor
  · simpa only [fun t => (h t).1] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
  · simpa only [fun t => (h t).2] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))

end Thread.Flow
