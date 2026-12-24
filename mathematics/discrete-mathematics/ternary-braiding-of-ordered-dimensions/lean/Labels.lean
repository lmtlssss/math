import Packet
import RingLoss

/-!
# The original labels and the two slices

Splitting at an arbitrary finite subset is a bijection. Reassemble the
survivor and discarded coordinates with this bijection to evaluate the
original amplitude. This is exactly the slice used by each loss theorem.
-/
noncomputable section
namespace Thread

variable {ι κ α : Type}

theorem diagonal_reindex (e : ι ≃ κ) (x : κ → α) (c : κ → Bool) :
    (x ∘ e, c ∘ e) ∈ Set.range (diagonal ι) ↔ (x,c) ∈ Set.range (diagonal κ) := by
  constructor
  · rintro ⟨p,h⟩
    refine ⟨p, Prod.ext ?_ ?_⟩
    · funext j
      obtain ⟨i,rfl⟩ := e.surjective j
      exact congrFun (congrArg Prod.fst h) i
    · funext j
      obtain ⟨i,rfl⟩ := e.surjective j
      exact congrFun (congrArg Prod.snd h) i
  · rintro ⟨p,h⟩
    exact ⟨p,Prod.ext (funext fun i => congrFun (congrArg Prod.fst h) (e i))
      (funext fun i => congrFun (congrArg Prod.snd h) (e i))⟩

theorem intact_reindex [Fintype α] (e : ι ≃ κ) (x : κ → α) (c : κ → Bool) :
    intact ι α (x ∘ e) (c ∘ e) = intact κ α x c := by
  by_cases h : (x,c) ∈ Set.range (diagonal κ)
  · have h' := (diagonal_reindex e x c).mpr h
    simp only [intact, h', h, ite_true]
  · have h' := (diagonal_reindex e x c).not.mpr h
    simp only [intact, h', h, ite_false]

theorem packet_reindex [Nonempty ι] [Nonempty κ] (e : ι ≃ κ)
    (u : ℤ × Bool → ℂ) (x : κ → ℤ) (c : κ → Bool) :
    packet ι u (x ∘ e) (c ∘ e) = packet κ u x c := by
  by_cases h : (x,c) ∈ Set.range (diagonal κ)
  · obtain ⟨⟨a,b⟩,h⟩ := h
    have hx : (fun _ : κ => a) = x := congrArg Prod.fst h
    have hc : (fun _ : κ => b) = c := congrArg Prod.snd h
    subst x c
    exact (packet_on ι u a b).trans (packet_on κ u a b).symm
  · have h' := (diagonal_reindex e x c).not.mpr h
    simp only [packet, h', h, ite_false]

variable [Fintype ι] [DecidableEq ι] (S : Finset ι)

/-- Each original index belongs to exactly one of the two label sets. -/
def splitLabels : ι ≃ (↥S ⊕ ↥(Sᶜ)) where
  toFun i := if h : i ∈ S then Sum.inl ⟨i,h⟩ else Sum.inr ⟨i,Finset.mem_compl.mpr h⟩
  invFun := Sum.elim Subtype.val Subtype.val
  left_inv i := by by_cases h : i ∈ S <;> simp [h]
  right_inv := by
    rintro (⟨i,h⟩|⟨i,h⟩)
    · simp [h]
    · simp [Finset.mem_compl.mp h]

def joinLabels (x : ↥S → α) (r : ↥(Sᶜ) → α) : ι → α :=
  Sum.elim x r ∘ splitLabels S

@[simp] theorem joinLabels_keep (x : ↥S → α) (r : ↥(Sᶜ) → α) (i : ↥S) :
    joinLabels S x r i.val = x i := by
  simp [joinLabels, splitLabels, i.property]

@[simp] theorem joinLabels_remove (x : ↥S → α) (r : ↥(Sᶜ) → α) (i : ↥(Sᶜ)) :
    joinLabels S x r i.val = r i := by
  simp [joinLabels, splitLabels, Finset.mem_compl.mp i.property]

/-- A discarded basis label selects precisely this slice of the original ring state. -/
theorem lostSlice_original [Fintype α] (r : (↥(Sᶜ) → α) × (↥(Sᶜ) → Bool))
    (x : ↥S → α) (c : ↥S → Bool) :
    lostSlice (↥S) r x c = intact ι α (joinLabels S x r.1) (joinLabels S c r.2) :=
  (intact_reindex (splitLabels S) (Sum.elim x r.1) (Sum.elim c r.2)).symm

/-- The same label split realizes the partial trace of any aligned packet. -/
theorem packetSlice_original [Nonempty ι] [Nonempty (↥S)]
    (u : ℤ × Bool → ℂ) (r : (↥(Sᶜ) → ℤ) × (↥(Sᶜ) → Bool))
    (x : ↥S → ℤ) (c : ↥S → Bool) :
    packetSlice (↥S) u r x c = packet ι u (joinLabels S x r.1) (joinLabels S c r.2) :=
  (packet_reindex (splitLabels S) u (Sum.elim x r.1) (Sum.elim c r.2)).symm

end Thread
