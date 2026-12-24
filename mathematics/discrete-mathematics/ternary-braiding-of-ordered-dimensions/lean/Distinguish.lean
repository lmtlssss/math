import Density

/-!
# Perfect discrimination with one parity wire

The two inputs have the same probabilities in the direction basis and
the same reduced density matrix on each proper subset. One joint Walsh
transform and a reversible XOR into any chosen wire recover the sign.
-/

noncomputable section
open Finset
open scoped ComplexConjugate
namespace Thread

variable {ι κ ν : Type} [Fintype ι] [DecidableEq ι]

/-- If two words agree on even one label, the sign cancels in their density entry. -/
theorem shared_entry {x y : ι → Bool} {i : ι} (h : x i = y i) :
    ghz ι false x * conj (ghz ι false y) = ghz ι true x * conj (ghz ι true y) := by
  cases hb : x i with
  | false =>
    have hx : x ≠ (fun _ => true) := fun e => Bool.false_ne_true (hb.symm.trans (congrFun e i))
    have hy : y ≠ (fun _ => true) := fun e =>
      Bool.false_ne_true (hb.symm.trans (h.trans (congrFun e i)))
    simp only [ghz, ite_eq_right hx, ite_eq_right hy]
    split_ifs <;> simp
  | true =>
    have hx : x ≠ (fun _ => false) := fun e => Ne.symm Bool.false_ne_true (hb.symm.trans (congrFun e i))
    have hy : y ≠ (fun _ => false) := fun e =>
      Ne.symm Bool.false_ne_true (hb.symm.trans (h.trans (congrFun e i)))
    simp [ghz,hx,hy]

theorem direction_probability [Nonempty ι] (c : ι → Bool) :
    ‖ghz ι false c‖^2 = ‖ghz ι true c‖^2 := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  have h := shared_entry (x := c) (y := c) (i := i) rfl
  simpa only [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_inj] using h

/-- z is a complete direction-basis label for the discarded system.
    e can be any partition and ordering of the original labels. -/
def reducedGHZ [Fintype ν] [DecidableEq ν] (e : κ ⊕ ν ≃ ι) (minus : Bool)
    (x y : κ → Bool) : ℂ :=
  ∑ z : ν → Bool, ghz ι minus (Sum.elim x z ∘ e.symm) *
    conj (ghz ι minus (Sum.elim y z ∘ e.symm))

theorem proper_marginal [Fintype ν] [DecidableEq ν] [Nonempty ν]
    (e : κ ⊕ ν ≃ ι) (x y : κ → Bool) :
    reducedGHZ e false x y = reducedGHZ e true x y := by
  obtain ⟨j⟩ := ‹Nonempty ν›
  apply Finset.sum_congr rfl
  intro z _
  apply shared_entry (i := e (Sum.inr j))
  simp

/-- Amplitudes after the joint Walsh transform and the reversible parity permutation. -/
def readout (i : ι) (minus : Bool) (y : ι → Bool) : ℂ :=
  walsh (ghz ι minus) ((parityWire i).symm y)

/-- Read only the selected wire, summing over every other direction. -/
def readoutProb (i : ι) (minus answer : Bool) : ℝ :=
  ∑ y : ι → Bool, if y i = answer then ‖readout i minus y‖^2 else 0

theorem readout_support (i : ι) (minus : Bool) (y : ι → Bool) :
    readout i minus y ≠ 0 ↔ y i = minus := by
  rw [readout, ghz_support, ← parityWire_spec i, Equiv.apply_symm_apply, eq_comm]

theorem readout_norm (i : ι) (minus : Bool) :
    (∑ y : ι → Bool, ‖readout i minus y‖^2) = 1 := by
  have : Nonempty ι := ⟨i⟩
  unfold readout
  rw [Equiv.sum_comp (parityWire i).symm (fun w => ‖walsh (ghz ι minus) w‖^2),
    walsh_norm, ghz_norm]

theorem perfect_readout (i : ι) (minus answer : Bool) :
    readoutProb i minus answer = if answer = minus then 1 else 0 := by
  rw [readoutProb]
  split_ifs with h
  · subst answer
    rw [← readout_norm i minus]
    apply Finset.sum_congr rfl
    intro y _
    by_cases hy : y i = minus
    · simp [hy]
    have hz : readout i minus y = 0 := by
      exact not_ne_iff.mp (mt (readout_support i minus y).mp hy)
    simp [hy, hz]
  · apply Finset.sum_eq_zero
    intro y _
    by_cases hy : y i = answer
    · have hz : readout i minus y = 0 :=
        not_ne_iff.mp (mt (readout_support i minus y).mp (hy ▸ h))
      simp [hz]
    simp [hy]

theorem ghz_orthogonal (ι : Type) [Fintype ι] [DecidableEq ι] :
    (∑ c, ghz ι false c * conj (ghz ι true c)) = 0 := by
  have hw := walsh_selfAdjoint (ghz ι false) (walsh (ghz ι true))
  rw [walsh_twice] at hw
  rw [← hw]
  apply Finset.sum_eq_zero
  intro w _
  by_cases he : walsh (ghz ι false) w = 0
  · simp [he]
  have ho : walsh (ghz ι true) w = 0 := by
    by_contra h
    exact Bool.false_ne_true (((ghz_support false w).mp he).trans
      ((ghz_support true w).mp h).symm)
  simp [ho]

/-- Every nonempty proper cut, without any condition on the choice of the carrier. -/
theorem distinguish (ι κ : Type) [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    [Nonempty ι] [Nonempty κ] (i : ι ⊕ κ) :
    (∀ b, (∑ c, ‖ghz (ι ⊕ κ) b c‖^2) = 1) ∧
    (∀ c, ‖ghz (ι ⊕ κ) false c‖^2 = ‖ghz (ι ⊕ κ) true c‖^2) ∧
    (∀ x y : ι → Bool, reducedGHZ (Equiv.refl (ι ⊕ κ)) false x y =
      reducedGHZ (Equiv.refl (ι ⊕ κ)) true x y) ∧
    (∀ minus answer, readoutProb i minus answer = if answer = minus then 1 else 0) :=
  ⟨ghz_norm _, direction_probability, proper_marginal _, perfect_readout i⟩

/-- The labels may be indexed by any finite type. The partial trace includes
    the empty retained system and every nonempty proper subset. -/
theorem distinguish_set (s : Finset ι) (hs : s ≠ univ) (i : ι) :
    (∀ b, (∑ c, ‖ghz ι b c‖^2) = 1) ∧
    (∀ c, ‖ghz ι false c‖^2 = ‖ghz ι true c‖^2) ∧
    (∀ x y : ↥s → Bool,
      reducedGHZ (Equiv.sumCompl (fun j => j ∈ s)) false x y =
      reducedGHZ (Equiv.sumCompl (fun j => j ∈ s)) true x y) ∧
    (∀ minus answer, readoutProb i minus answer = if answer = minus then 1 else 0) := by
  have : Nonempty ι := ⟨i⟩
  have h : ∃ j, j ∉ s := by
    by_contra! h
    exact hs (Finset.eq_univ_of_forall h)
  obtain ⟨j,hj⟩ := h
  have : Nonempty {k : ι // k ∉ s} := ⟨⟨j,hj⟩⟩
  exact ⟨ghz_norm _, direction_probability, fun x y => proper_marginal _ _ _, perfect_readout i⟩

end Thread
