import Dispersion
import RingLoss
import Packet

/-! The two Brunnian assertions, for an arbitrary finite set of labels.
The surviving labels are any proper subset with at least two elements. -/
noncomputable section
open Filter Topology
open scoped Classical
namespace Thread

theorem brunnian {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ}
    (hn : 3 ≤ n) (hc : Fintype.card ι = n)
    (S : Finset ι) (hk : 2 ≤ S.card) (hl : S.card < n) (D : ℕ) :
    (∀ (d : ℕ) [NeZero d],
      (∑ p : (ι → ZMod d) × (ι → Bool), ‖intact ι (ZMod d) p.1 p.2‖ ^ 2) = 1 ∧
      (∀ t, evolve jump (coin n 1) (intact ι (ZMod d)) t = intact ι (ZMod d)) ∧
      ∀ t, (∑ p : (ι → ZMod d) × (ι → Bool), if nearRing 0 p.1 then
        ‖evolve jump (coin n 1) (intact ι (ZMod d)) t p.1 p.2‖ ^ 2 else 0) = 1) ∧
    (∀ t, Tendsto (ringLoss (↥S) (↥(Sᶜ)) n D t) atTop (𝓝 (lineMean (↥S) n D t))) ∧
    Tendsto (fun t => limUnder atTop (ringLoss (↥S) (↥(Sᶜ)) n D t)) atTop (𝓝 0) := by
  have hS : Fintype.card (↥S) = S.card := Fintype.card_coe _
  have : Nonempty (↥(Sᶜ)) := Fintype.card_pos_iff.mp (by
    rw [Fintype.card_coe, Finset.card_compl, hc]; omega)
  refine ⟨fun d _ => ?_,ringLoss_inner _ _ _ _,ringLoss_limit _ _ _ _ ?_⟩
  · obtain ⟨hnorm,hfix⟩ := ringEigen ι n d hn hc
    exact ⟨hnorm,hfix,ringCertain ι n d hn hc⟩
  · exact line_loss _ hn (Or.inl rfl) (by omega) (by omega) D

theorem localized {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {n : ℕ}
    (hn : 3 ≤ n) (hc : Fintype.card ι = n)
    (S : Finset ι) [Nonempty (↥S)] (hk : 2 ≤ S.card) (hl : S.card < n) (D : ℕ)
    (u : ℤ × Bool → ℂ) (hu : Summable fun p => ‖u p‖^2) :
    (∀ t, evolve jump (coin n 2) (packet ι u) t = packet ι (packetRun u t)) ∧
    Tendsto (packetProbability (↥S) (↥(Sᶜ)) n D u) atTop (𝓝 0) := by
  have hS : Fintype.card (↥S) = S.card := Fintype.card_coe _
  have : Nonempty (↥(Sᶜ)) := Fintype.card_pos_iff.mp (by
    rw [Fintype.card_coe, Finset.card_compl,hc]; omega)
  exact ⟨packet_evolve hn hc u,packet_loss _ _ _ _ u hu
    (line_loss _ hn (Or.inr rfl) (by omega) (by omega) D)⟩

theorem arbitrary_order (n k : ℕ) (hn : 3 ≤ n) (hk : 2 ≤ k) (hl : k < n) (D : ℕ) :
    Tendsto (fun t => limUnder atTop (ringLoss (Fin k) (Fin (n-k)) n D t)) atTop (𝓝 0) := by
  have : Nonempty (Fin (n-k)) := Fin.pos_iff_nonempty.mp (by omega)
  exact ringLoss_limit _ _ _ _ (line_loss _ hn (Or.inl rfl) (by simpa) (by simpa) D)

end Thread
