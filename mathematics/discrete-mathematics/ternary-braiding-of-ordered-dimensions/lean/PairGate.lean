import Packet
import UnitWalk

/-!
# Pairwise implementation and conservation for a localized packet

A contact is an unordered two-element subset on which position is constant.
Its two Walsh labels suffice to compute the multiplier. The order of contacts
does not matter, even when two contacts share a walker.
-/

noncomputable section
namespace Thread

variable {ι α : Type} [Fintype ι] [DecidableEq ι] [DecidableEq α]

def contacts (x : ι → α) : Finset (Finset ι) :=
  (Finset.univ.powersetCard 2).filter (fun t => ∀ i ∈ t, ∀ j ∈ t, x i = x j)

theorem contacts_partition (x : ι → α) :
    contacts x = (sites x).biUnion (fun s => s.powersetCard 2) := by
  ext t
  rw [contacts, Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_biUnion]
  constructor
  · rintro ⟨⟨_,ht⟩,he⟩
    obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < t.card by omega)
    refine ⟨Finset.univ.filter (fun j => x j = x i),
      Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩, Finset.mem_powersetCard.mpr ⟨?_, ht⟩⟩
    intro j hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, he j hj i hi⟩
  · rintro ⟨s,hs,h⟩
    obtain ⟨hsub,ht⟩ := Finset.mem_powersetCard.mp h
    obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hs
    refine ⟨⟨Finset.subset_univ _,ht⟩,?_⟩
    intro i hi j hj
    exact (Finset.mem_filter.mp (hsub hi)).2.trans (Finset.mem_filter.mp (hsub hj)).2.symm

theorem contacts_disjoint (x : ι → α) :
    (↑(sites x) : Set (Finset ι)).PairwiseDisjoint (fun s => s.powersetCard 2) := by
  intro s hs t ht hne
  apply Finset.disjoint_left.mpr
  intro p hp hq
  obtain ⟨hsub,hcard⟩ := Finset.mem_powersetCard.mp hp
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < p.card by omega)
  exact sites_disjoint ht hs hne i (hsub hi) ((Finset.mem_powersetCard.mp hq).1 hi)

/-- The product has one factor for each pair at contact, with the original n. -/
theorem contact_product (n q : ℕ) (x : ι → α) (w : ι → Bool) :
    coinPhase n q x w = ∏ p ∈ contacts x, phase n q 2 (weight p w) := by
  rw [contacts_partition, Finset.prod_biUnion (contacts_disjoint x), coinPhase_pairs]

def applyPair (n q : ℕ) (p : Finset ι) : ((ι → Bool) → ℂ) → (ι → Bool) → ℂ :=
  walshGate (fun w => phase n q 2 (weight p w))

theorem applyPair_gate (n q : ℕ) {i j : ι} (h : i ≠ j) (f : (ι → Bool) → ℂ) :
    applyPair n q {i,j} f = walshGate (fun w => gate n q (w i) (w j)) f := by
  unfold applyPair weight
  simp_rw [phase_pair n q _ i j h]

theorem applyPair_comm (n q : ℕ) (p r : Finset ι) (f : (ι → Bool) → ℂ) :
    applyPair n q p (applyPair n q r f) = applyPair n q r (applyPair n q p f) :=
  walshGate_comm _ _ _

theorem applyPairs_spec (n q : ℕ) (l : List (Finset ι)) (f : (ι → Bool) → ℂ) (w : ι → Bool) :
    walsh (l.foldr (applyPair n q) f) w =
    (l.map (fun p => phase n q 2 (weight p w))).prod * walsh f w := by
  induction l with
  | nil => simp
  | cons p l ih =>
    rw [List.foldr_cons, applyPair, walshGate_spec, ih, List.map_cons, List.prod_cons, mul_assoc]

theorem pairwise_coin (n q : ℕ) (x : ι → α) (l : List (Finset ι))
    (hd : l.Nodup) (hc : l.toFinset = contacts x) (f : (ι → Bool) → ℂ) :
    l.foldr (applyPair n q) f = coin n q x f := by
  apply walsh_injective
  funext w
  rw [applyPairs_spec, coin_spec, contact_product, ← hc, List.prod_toFinset _ hd]

/-- The packet at every time remains square summable with its initial norm. -/
theorem packetRun_norm {n : ℕ} (hn : 3 ≤ n) (hcard : Fintype.card ι = n)
    [Nonempty ι] (u : ℤ × Bool → ℂ) (hu : Summable fun p => ‖u p‖ ^ 2) (t : ℕ) :
    (Summable fun p => ‖packetRun u t p‖ ^ 2) ∧
    (∑' p, ‖packetRun u t p‖ ^ 2) = ∑' p, ‖u p‖ ^ 2 := by
  have hh := UnitaryWalk.conserve jump n 2 (packet ι u) (packet_norm ι u hu).1 t
  rw [packet_evolve hn hcard, (packet_norm ι u hu).2] at hh
  have hs := hh.1.comp_injective (diagonal_injective ι ℤ)
  have hsum : Summable (fun p => ‖packetRun u t p‖ ^ 2) := by
    simpa only [Function.comp_def, diagonal, packet_on] using hs
  exact ⟨hsum, (packet_norm ι (packetRun u t) hsum).2.symm.trans hh.2⟩


open scoped Classical in
theorem packetCertain {n : ℕ} (hn : 3 ≤ n) (hcard : Fintype.card ι = n)
    [Nonempty ι] (u : ℤ × Bool → ℂ) (hu : Summable fun p => ‖u p‖ ^ 2)
    (hunit : ∑' p, ‖u p‖ ^ 2 = 1) (t : ℕ) :
    (∑' p : (ι → ℤ) × (ι → Bool), if nearPhysical 0 p.1 then
      ‖evolve jump (coin n 2) (packet ι u) t p.1 p.2‖ ^ 2 else 0) = 1 := by
  obtain ⟨hs,he⟩ := packetRun_norm hn hcard u hu t
  rw [packet_evolve hn hcard, ← hunit, ← he, ← (packet_norm ι _ hs).2]
  apply tsum_congr
  intro p
  by_cases hp : p ∈ Set.range (diagonal ι)
  · obtain ⟨⟨a,b⟩,rfl⟩ := hp
    have h : nearPhysical 0 (diagonal ι (a,b)).1 :=
      fun _ _ => by simp [diagonal]
    rw [ite_eq_left h]
  · have hz : packet ι (packetRun u t) p.1 p.2 = 0 := by
      rw [packet, ite_eq_right hp]
    simp [hz]

end Thread
