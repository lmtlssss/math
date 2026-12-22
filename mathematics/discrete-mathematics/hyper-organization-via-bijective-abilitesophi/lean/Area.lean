import Profile
import Noise
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! The rank integral and Watanabe's decomposition for actual finite laws.
The rank function is extended constantly past the last attainable threshold.
On the integration interval it is exactly the least number of wires. -/
noncomputable section
namespace Abilitesophi.Projection
open Finset MeasureTheory
variable {I : Type} [DecidableEq I] [Fintype I]

def rankStep (P : Law (Bits I)) (q : ℝ) : ℝ :=
  (radius P (min_le_right q (Δ P)) : ℝ)

theorem rankStep_eq (P : Law (Bits I)) {q : ℝ} (h : q ≤ Δ P) :
    rankStep P q = (radius P h : ℝ) := by
  unfold rankStep
  simp only [min_eq_left h]

theorem rankStep_mono (P : Law (Bits I)) : Monotone (rankStep P) := by
  intro x y h
  apply Nat.cast_le.mpr
  rw [radius_le]
  exact (min_le_min_right _ h).trans (Nat.find_spec (reached P (min_le_right y (Δ P))))

theorem rank_on_interval (P : Law (Bits I)) (k : ℕ) {q : ℝ}
    (h : q ∈ Set.Ioc (D P k) (D P (k+1))) :
    rankStep P q = (k:ℝ)+1 := by
  have hq := h.2.trans (at_top P _)
  rw [rankStep_eq P hq,(threshold_cell P hq k).mpr h,Nat.cast_succ]

theorem rank_integral_cell (P : Law (Bits I)) (k : ℕ) :
    (∫ q in D P k..D P (k+1), rankStep P q) =
      ((k:ℝ)+1) * (D P (k+1)-D P k) := by
  calc
    _ = ∫ _ in D P k..D P (k+1), ((k:ℝ)+1) := by
      apply intervalIntegral.integral_congr_Ioo_of_le (increasing P (Nat.le_succ k))
      exact fun _ h => rank_on_interval P k ⟨h.1,h.2.le⟩
    _ = _ := by rw [intervalIntegral.integral_const,smul_eq_mul,mul_comm]

theorem rank_integral (P : Law (Bits I)) :
    (∫ q in (0:ℝ)..Δ P, rankStep P q) =
      ∑ k ∈ range (Fintype.card I), ((k:ℝ)+1) * (D P (k+1)-D P k) := by
  have e := intervalIntegral.sum_integral_adjacent_intervals (a := D P)
    (n := Fintype.card I) (μ := volume) (f := rankStep P)
    (fun _ _ => (rankStep_mono P).intervalIntegrable)
  simp only [rank_integral_cell,no_wires] at e
  exact e.symm

theorem mean_integral (P : Law (Bits I)) :
    mean P = (∫ q in (0:ℝ)..Δ P, rankStep P q) / Δ P := by
  rw [rank_integral,mean_ranks]

/-- The entropy of the one-coordinate observation, in bits. -/
def wireEntropy (P : Law (Bits I)) (i : I) := H (push P (view {i}))
def totalCorrelation (P : Law (Bits I)) := (∑ i, wireEntropy P i) - H P

theorem wire_deficit (P : Law (Bits I)) (i : I) :
    deficit P {i} = 1 - wireEntropy P i := by
  simp only [deficit,wireEntropy,card_singleton,Nat.cast_one]

theorem watanabe (P : Law (Bits I)) :
    Δ P = (∑ i, deficit P {i}) + totalCorrelation P := by
  simp only [wire_deficit,Δ,endpoint,totalCorrelation]
  exact Noise.total (wireEntropy P) (H P)

end Abilitesophi.Projection

namespace Abilitesophi.Profile
open Projection Finset
variable {I : Type} [DecidableEq I] [Fintype I]
variable {M : Finset I} (h : M.Nonempty) {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)

/-- With one marked wire the entire deficit is local. -/
theorem one_mark (i : I) :
    totalCorrelation (law (singleton_nonempty i) hp hp') = 0 := by
  have e := watanabe (law (singleton_nonempty i) hp hp')
  rw [sum_eq_single i,visible _ _ _ (Subset.refl _)] at e
  · linarith
  · intro j _ ne
    apply hidden
    simpa using Ne.symm ne
  · simp

/-- With two or more marks all singleton deficits vanish. -/
theorem nonlocal_marks (many : 1 < M.card) :
    (∀ i, wireEntropy (law h hp hp') i = 1) ∧
    totalCorrelation (law h hp hp') = Δ (law h hp hp') := by
  have e (i : I) : deficit (law h hp hp') {i} = 0 := by
    apply hidden
    intro sub
    have a := card_le_card sub
    rw [card_singleton] at a
    exact (not_le.mpr many) a
  constructor
  · intro i
    have z := e i
    rw [wire_deficit] at z
    exact (sub_eq_zero.mp z).symm
  · have w := watanabe (law h hp hp')
    simp only [e,sum_const_zero,zero_add] at w
    exact w.symm

theorem marked_correlation (many : 1 < M.card) :
    totalCorrelation (law h hp hp') = 1 - Concentration.binary p / Real.log 2 :=
  (nonlocal_marks h hp hp' many).2.trans (entropy_deficit h hp hp')

end Abilitesophi.Profile
