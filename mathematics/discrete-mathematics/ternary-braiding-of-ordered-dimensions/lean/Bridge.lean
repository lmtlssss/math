import Coin

/-!
# Two circuit identities for the contact gate

Walsh conjugation on the sum of two wire sets splits into two transforms.
This lets us check the 32-mode embedding on arbitrary spectator amplitudes.
The full-contact gate at tuning 2 is likewise checked on all amplitudes by
computing the XOR into a selected wire, applying a phase, then undoing.
-/

noncomputable section

namespace Thread

open Finset

section Spectators

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

theorem rawWalsh_split (f : (ι ⊕ κ → Bool) → ℂ) (w : ι ⊕ κ → Bool) :
    rawWalsh f w =
    ∑ y : κ → Bool, walshChar (w ∘ Sum.inr) y *
      rawWalsh (fun x => f (Sum.elim x y)) (w ∘ Sum.inl) := by
  let e := Equiv.sumArrowEquivProdArrow ι κ Bool
  rw [rawWalsh, ← e.symm.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [rawWalsh, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  unfold walshChar
  rw [Fintype.prod_sum_type]
  change
    ((∏ i, signBit (w (Sum.inl i)) (x i)) *
      ∏ j, signBit (w (Sum.inr j)) (y j)) * f (Sum.elim x y) = _
  simp only [Function.comp_apply]
  ring

theorem rawWalsh_gate (d f : (ι → Bool) → ℂ) (w : ι → Bool) :
    rawWalsh (walshGate d f) w = d w * rawWalsh f w := by
  have h := walshGate_spec d f w
  unfold walsh at h
  rw [mul_left_comm (d w)] at h
  have hs : walshScale ι ≠ 0 := by
    intro hz
    have h1 := walshScale_sq ι
    simp [hz] at h1
  exact mul_left_cancel₀ hs h

/-- Lifting a diagonal phase along unused wires tensors its gate with identity. -/
theorem walshGate_tensor_identity (d : (ι → Bool) → ℂ) (f : (ι ⊕ κ → Bool) → ℂ) :
    walshGate (fun w => d (w ∘ Sum.inl)) f =
    fun c => walshGate d (fun x => f (Sum.elim x (c ∘ Sum.inr))) (c ∘ Sum.inl) := by
  apply walsh_injective
  funext w
  rw [walshGate_spec, walsh, walsh, rawWalsh_split, rawWalsh_split, mul_left_comm]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  change d (w ∘ Sum.inl) * (walshChar (w ∘ Sum.inr) y *
    rawWalsh (fun x => f (Sum.elim x y)) (w ∘ Sum.inl)) =
    walshChar (w ∘ Sum.inr) y * rawWalsh (walshGate d (fun x => f (Sum.elim x y)))
      (w ∘ Sum.inl)
  rw [rawWalsh_gate, mul_left_comm]

theorem pulsar_mode_count :
    Fintype.card (Fin 2 ⊕ Fin 3 → Bool) = 32 ∧ Fintype.card (Fin 3 → Bool) = 8 := by
  simp

/-- The same four multipliers act independently on each of eight spectator labels. -/
theorem pulsar_lift (n q : ℕ) (f : (Fin 2 ⊕ Fin 3 → Bool) → ℂ) :
    walshGate (fun w => gate n q (w (.inl 0)) (w (.inl 1))) f =
    fun c => walshGate (fun w : Fin 2 → Bool => gate n q (w 0) (w 1))
      (fun x => f (Sum.elim x (c ∘ Sum.inr))) (c ∘ Sum.inl) :=
  walshGate_tensor_identity (fun w : Fin 2 → Bool => gate n q (w 0) (w 1)) f

end Spectators

section Parity

variable {ι α : Type*} [DecidableEq ι]

/-- XOR from the labels in s into a target wire. -/
def xorInto (i : ι) (s : Finset ι) (w : ι → Bool) : ι → Bool :=
  Function.update w i (Bool.xor (w i) (decide (Odd (weight s w))))

@[simp] theorem xorInto_empty (i : ι) (w : ι → Bool) : xorInto i ∅ w = w := by
  simp [xorInto, weight]

theorem parity_insert (s : Finset ι) (j : ι) (hj : j ∉ s) (w : ι → Bool) :
    decide (Odd (weight (insert j s) w)) =
      Bool.xor (w j) (decide (Odd (weight s w))) := by
  have hf : j ∉ s.filter (fun i => w i = true) :=
    fun h => hj (Finset.mem_filter.mp h).1
  unfold weight
  rw [Finset.filter_insert]
  cases h : w j <;> simp [hf]
  simp only [Nat.odd_add_one, decide_not]

/-- One more control wire adds one controlled XOR. -/
theorem xorInto_insert (i : ι) (s : Finset ι) (j : ι) (hj : j ∉ s)
    (hne : j ≠ i) (w : ι → Bool) :
    xorInto i (insert j s) w = Function.update (xorInto i s w) i
      (Bool.xor (xorInto i s w i) (xorInto i s w j)) := by
  simp only [xorInto, parity_insert s j hj w, Function.update_self,
    Function.update_of_ne hne, Function.update_idem]
  cases w i <;> cases w j <;> cases decide (Odd (weight s w)) <;> rfl

theorem xorInto_involutive (i : ι) (s : Finset ι) (hi : i ∉ s) :
    Function.Involutive (xorInto i s) := by
  intro w
  have hw : weight s (xorInto i s w) = weight s w := by
    unfold weight
    congr 1
    refine Finset.filter_congr ?_
    intro j hj
    have hne : j ≠ i := fun h => hi (h ▸ hj)
    simp [xorInto, hne]
  change Function.update (xorInto i s w) i
    (Bool.xor (xorInto i s w i) (decide (Odd (weight s (xorInto i s w))))) = w
  rw [hw]
  simp only [xorInto, Function.update_self, Function.update_idem]
  rw [show Bool.xor (Bool.xor (w i) (decide (Odd (weight s w))))
      (decide (Odd (weight s w))) = w i by
    cases w i <;> cases decide (Odd (weight s w)) <;> rfl]
  exact Function.update_eq_self _ _

variable [Fintype ι] [DecidableEq α]

/-- Select one wire to hold the full Walsh parity. -/
def parityWire (i : ι) : (ι → Bool) ≃ (ι → Bool) where
  toFun := xorInto i (univ.erase i)
  invFun := xorInto i (univ.erase i)
  left_inv := xorInto_involutive i _ (notMem_erase _ _)
  right_inv := xorInto_involutive i _ (notMem_erase _ _)

theorem parityWire_spec (i : ι) (w : ι → Bool) :
    parityWire i w i = decide (Odd (weight univ w)) := by
  have h := parity_insert (univ.erase i) i (notMem_erase _ _) w
  rw [insert_erase (mem_univ i)] at h
  change xorInto i (univ.erase i) w i = _
  simpa only [xorInto, Function.update_self] using h.symm

/-- Apply diag(1, -i) to the selected wire after the XOR permutation. -/
def wirePhase (i : ι) (g : (ι → Bool) → ℂ) (w : ι → Bool) : ℂ :=
  (if w i then -Complex.I else 1) * g w

theorem abilitesophi_parity {n : ℕ} (hn : 3 ≤ n) (hcard : Fintype.card ι = n)
    (a : α) (i : ι) (f : (ι → Bool) → ℂ) :
    coin n 2 (fun _ : ι => a) f =
      walsh ((wirePhase i (walsh f ∘ (parityWire i).symm)) ∘ parityWire i) := by
  apply walsh_injective
  rw [walsh_twice]
  funext w
  rw [coin_spec, coinPhase_full hn hcard, Function.comp_apply, wirePhase,
    Function.comp_apply, Equiv.symm_apply_apply, parityWire_spec]
  rcases Nat.even_or_odd (weight univ w) with he | ho
  · simp [phase_even n 2 _ hn he, Nat.not_odd_iff_even.mpr he]
  · simp [phase_odd n _ hn ho, ho]

end Parity
end Thread
