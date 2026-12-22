import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Extending a whole family of finite tests to all legal instruments at the same budget. -/
noncomputable section
namespace Abilitesophi.Net
open Set

variable {X Y A : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]

theorem cover [CompactSpace X] {t : X → Y} (ht : Continuous t) (L : ℝ)
    {δ : ℝ} (hd : 0 < δ) :
    ∃ s : Finset X, ∀ x : X, ∃ y ∈ s, L * dist x y + dist (t x) (t y) < δ := by
  let U (y : X) := {x | L * dist x y + dist (t x) (t y) < δ}
  have ho (y : X) : IsOpen (U y) := by
    exact isOpen_lt ((continuous_const.mul (continuous_id.dist continuous_const)).add
      (ht.dist continuous_const)) continuous_const
  have hc : univ ⊆ ⋃ y, U y := by
    intro x _
    exact mem_iUnion.mpr ⟨x, by simpa [U] using hd⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover U ho hc
  refine ⟨s, fun x => ?_⟩
  obtain ⟨y, hy⟩ := mem_iUnion.mp (hs (mem_univ x))
  obtain ⟨hey, hxy⟩ := mem_iUnion.mp hy
  exact ⟨y,hey,hxy⟩

/-- A may itself contain a choice of workspace and a finite list of gates.
The predicate ok can specify any resource bound common to the finite tests. -/
theorem uniform [CompactSpace X] {t : X → Y} (ht : Continuous t)
    (out : A → X → Y) (ok : A → Prop) (L : ℝ)
    (lip : ∀ a, ok a → ∀ x y, dist (out a x) (out a y) ≤ L * dist x y)
    (finite : ∀ s : Finset X, ∃ a, ok a ∧ ∀ x ∈ s, dist (out a x) (t x) ≤ 3/100) :
    ∃ a, ok a ∧ ∀ x, dist (out a x) (t x) ≤ 6/100 := by
  obtain ⟨s, hs⟩ := cover ht L (by norm_num : (0:ℝ) < 3/100)
  obtain ⟨a, ha, h⟩ := finite s
  refine ⟨a,ha,fun x => ?_⟩
  obtain ⟨y,hy,hd⟩ := hs x
  rw [dist_comm (t x)] at hd
  linarith only [dist_triangle (out a x) (out a y) (t x),
    dist_triangle (out a y) (t y) (t x), h y hy, lip a ha x y, hd]

/-- The finite covers can be chosen before the output workspace has been fixed. -/
theorem finite_to_all [CompactSpace X] {t : X → Y} (ht : Continuous t) (L : ℝ) :
    ∃ s : Finset X, ∀ f : X → Y,
      (∀ x y, dist (f x) (f y) ≤ L * dist x y) →
      (∀ x ∈ s, dist (f x) (t x) ≤ 3/100) → ∀ x, dist (f x) (t x) ≤ 6/100 := by
  obtain ⟨s, hs⟩ := cover ht L (by norm_num : (0:ℝ) < 3/100)
  refine ⟨s,fun f lip h x => ?_⟩
  obtain ⟨y,hy,hd⟩ := hs x
  rw [dist_comm (t x)] at hd
  linarith only [dist_triangle (f x) (f y) (t x),
    dist_triangle (f y) (t y) (t x), h y hy, lip x y, hd]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [FiniteDimensional ℂ H]

def instruments (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] :
    Set (H →L[ℂ] H) := {U | ∀ x, ‖U x‖ = ‖x‖}

theorem closed_oracles (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] :
    IsClosed (instruments H) := by
  rw [show instruments H = ⋂ x : H, {U : H →L[ℂ] H | ‖U x‖ = ‖x‖} by
    ext U
    simp [instruments]]
  apply isClosed_iInter
  exact fun x => isClosed_eq (continuous_id.clm_apply continuous_const).norm continuous_const

theorem compact_oracles (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] : IsCompact (instruments H) := by
  let _ := FiniteDimensional.proper ℂ (H →L[ℂ] H)
  apply (isCompact_closedBall (0 : H →L[ℂ] H) 1).of_isClosed_subset (closed_oracles H)
  intro U hu
  rw [Metric.mem_closedBall, dist_zero_right]
  apply U.opNorm_le_bound (by norm_num)
  intro x
  rw [hu x, one_mul]

abbrev Oracle (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] :=
  ↥(instruments H)

instance oracle_space : CompactSpace (Oracle H) :=
  isCompact_iff_compactSpace.mp (compact_oracles H)

def gate (U : Oracle H) : H ≃ₗᵢ[ℂ] H :=
  let f : H →ₗᵢ[ℂ] H := {toLinearMap := U.val.toLinearMap, norm_map' := U.property}
  f.toLinearIsometryEquiv rfl

def point (U : H ≃ₗᵢ[ℂ] H) : Oracle H :=
  ⟨U.toContinuousLinearEquiv.toContinuousLinearMap,U.norm_map⟩

theorem gate_point (U : H ≃ₗᵢ[ℂ] H) : gate (point U) = U := by ext; rfl

theorem distance (U V : Oracle H) (x : H) :
    ‖gate U x - gate V x‖ ≤ dist U V * ‖x‖ := by
  change ‖(U.val-V.val) x‖ ≤ dist U.val V.val * ‖x‖
  rw [dist_eq_norm]
  exact (U.val-V.val).le_opNorm x

theorem eval_cont (x : H) : Continuous (fun U : Oracle H => gate U x) := by
  change Continuous (fun U : Oracle H => U.val x)
  exact continuous_subtype_val.clm_apply continuous_const

end Abilitesophi.Net
