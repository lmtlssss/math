import Trace
import RingWalk

/-!
# Intact eigenstate and ordered limits after loss

The probability is computed by a partial trace over the discarded labels.
Each surviving slice evolves unobserved up to the measurement time. For
fixed time and all sufficiently large rings the position average drops
out exactly. The remaining two line terms tend to zero separately.
-/
noncomputable section
open Filter Topology
open scoped Classical
namespace Thread

variable (ι : Type) [Fintype ι] [DecidableEq ι]

/-- Unit norm and invariance of the intact state, for every ring size. -/
theorem ringEigen (n d : ℕ) [NeZero d] (hn : 3 ≤ n) (hcard : Fintype.card ι = n) :
    (∑ p : (ι → ZMod d) × (ι → Bool), ‖intact ι (ZMod d) p.1 p.2‖ ^ 2) = 1 ∧
    ∀ t, evolve jump (coin n 1) (intact ι (ZMod d)) t = intact ι (ZMod d) := by
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  exact ⟨intact_norm ι (ZMod d), intact_fixed hn hcard⟩

/-- Each observation of the intact state has zero diameter with probability one. -/
theorem ringCertain (n d : ℕ) [NeZero d] (hn : 3 ≤ n) (hcard : Fintype.card ι = n)
    (t : ℕ) :
    (∑ p : (ι → ZMod d) × (ι → Bool), if nearRing 0 p.1 then
      ‖evolve jump (coin n 1) (intact ι (ZMod d)) t p.1 p.2‖ ^ 2 else 0) = 1 := by
  obtain ⟨hu,hfix⟩ := ringEigen ι n d hn hcard
  rw [hfix t, ← hu]
  apply Finset.sum_congr rfl
  intro p _
  by_cases hp : p ∈ Set.range (diagonal ι)
  · obtain ⟨⟨a,b⟩,rfl⟩ := hp
    have h : nearRing 0 (diagonal ι (a,b)).1 :=
      fun _ _ => ⟨0, by simp, by simp [diagonal]⟩
    rw [ite_eq_left h]
  · simp [intact, hp]

/-- Mean over the two surviving directions of the contact state. -/
def lineMean (n D t : ℕ) : ℝ :=
  (∑ b : Bool, ∑' p : (ι → ℤ) × (ι → Bool), if nearLine D p.1 then
    ‖evolve hop (coin n 1) (startAt ι (0 : ℤ) b) t p.1 p.2‖ ^ 2 else 0) / 2

variable (κ : Type) [Fintype κ] [DecidableEq κ]

/-- Born probability after evolving each slice of the reduced state. -/
def ringProb (n D t d : ℕ) [NeZero d] : ℝ :=
  ∑ u : (κ → ZMod d) × (κ → Bool), ∑ p : (ι → ZMod d) × (ι → Bool),
    if nearRing D p.1 then
      ‖evolve jump (coin n 1) (lostSlice ι u) t p.1 p.2‖ ^ 2 else 0

/-- Extend the positive ring sizes to a sequence on the naturals. -/
def ringLoss (n D t d : ℕ) : ℝ :=
  if h : d = 0 then 0 else
    let _ : NeZero d := ⟨h⟩
    ringProb ι κ n D t d

variable [Nonempty κ]

/-- Exact equality at fixed time holds uniformly over all larger rings. -/
theorem ringLoss_eq (n D t d : ℕ) (hd : 4*t+2 < d) :
    ringLoss ι κ n D t d = lineMean ι n D t := by
  have hd0 : d ≠ 0 := by omega
  have : NeZero d := ⟨hd0⟩
  have htr := lost_measure ι κ n 1 t
    (fun p : (ι → ZMod d) × (ι → Bool) => if nearRing D p.1 then 1 else 0)
  simp only [ite_mul, one_mul, zero_mul] at htr
  have hr (a : ZMod d) (c : Bool) := ring_line (ι := ι)
    (coin n 1) (coin n 1) (coin_zero n 1) (coin_zero n 1)
    (fun _ _ h => coin_congr n 1 h) a c D t hd
  simp only [hr, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at htr
  simp only [ringLoss, hd0, ↓reduceDIte, ringProb, lineMean]
  refine htr.trans ?_
  have hne : (Fintype.card (ZMod d) : ℝ) ≠ 0 := by positivity
  field_simp

theorem ringLoss_inner (n D t : ℕ) :
    Tendsto (ringLoss ι κ n D t) atTop (𝓝 (lineMean ι n D t)) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop (4*t+2)] with d hd
  exact (ringLoss_eq ι κ n D t d hd).symm

/-- The ring size tends to infinity first. The final limit is in time. -/
theorem ringLoss_limit (n D : ℕ)
    (h : ∀ b : Bool, Tendsto (fun t => ∑' p : (ι → ℤ) × (ι → Bool),
      if nearLine D p.1 then ‖evolve hop (coin n 1) (startAt ι (0 : ℤ) b) t p.1 p.2‖ ^ 2
      else 0) atTop (𝓝 0)) :
    Tendsto (fun t => limUnder atTop (ringLoss ι κ n D t)) atTop (𝓝 0) := by
  have hl (t : ℕ) := (ringLoss_inner ι κ n D t).limUnder_eq
  have hs := tendsto_finsetSum (a := fun _ : Bool => (0 : ℝ)) Finset.univ
    (f := fun (b : Bool) (t : ℕ) => ∑' p : (ι → ℤ) × (ι → Bool),
      if nearLine D p.1 then ‖evolve hop (coin n 1) (startAt ι (0 : ℤ) b) t p.1 p.2‖ ^ 2
      else 0) (fun b _ => h b)
  simpa only [hl, lineMean, Finset.sum_const_zero, zero_div] using hs.div_const (2 : ℝ)

end Thread
