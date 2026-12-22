import CircuitSigned
import FejerSign
import Mathlib.RingTheory.RootsOfUnity.Complex

noncomputable section
namespace Abilitesophi.FejerSign
open Real

/-- Choose the frequency internally, so the caller supplies no lattice assumptions. -/
theorem hard_pair {n : ℕ} (hn : 2^224 ≤ n) :
    ∃ (a : X → List ℂ) (E F : (X → ℝ) → ℝ) (A B : Moment.Law ℂ ℂ) (mid : ℝ),
    (∀ x, (a x).length = (n-1)+1) ∧
    (∀ x, ((a x).map (fun y => ‖y‖^2)).sum = 1) ∧
    (∀ x, ∀ y ∈ a x, (starRingEnd ℂ) y = y) ∧
    Dilution.Stable E ∧ Dilution.Stable F ∧ Moment.Matches A B (Fejer.depth n+1) ∧
    (∀ d, Truncated.Compatible a (n-1) d A root E) ∧
    (∀ d, Truncated.Compatible a (n-1) d B root F) ∧
    Gap E F (fun x => Concentration.entropy ((a x).map (fun y => ‖y‖^2))) mid := by
  have h := Complex.isPrimitiveRoot_exp (8*n) (by omega)
  obtain ⟨E,F,A,B,mid,hs⟩ := signed_gap h hn
  exact ⟨_,E,F,A,B,mid,length _ n,mass h (by omega),
    fun x => (actual h (by omega) x).2,hs⟩

/-- The heavy-atom lower estimate absorbs the finite initial range of the
signed construction. The resulting constant is independent of the precision. -/
theorem all_sizes {N q : ℕ} {ε : ℝ} (hn : 2 ≤ N) (he : 0 < ε)
    (hs : ε ≤ 1/32) (ok : Circuit.possible N ε q)
    (large : 2^224 < N → √((N:ℝ)/ε) / 2^42 < q) :
    √((N:ℝ)/ε) + log N / log 2 / ε ≤ 2^119 * (q:ℝ) := by
  have hv := Circuit.necessary hn he hs ok
  have hv' : log N / log 2 / ε ≤ 60 * q := (div_le_iff₀ he).mpr hv
  have hq : 0 ≤ (q:ℝ) := by positivity
  by_cases big : 2^224 < N
  · linarith [large big]
  have nmax : (N:ℝ) ≤ 2^224 := by exact_mod_cast (le_of_not_gt big)
  have nmin : (2:ℝ) ≤ N := by exact_mod_cast hn
  have l1 : 1 ≤ log N / log 2 := by
    apply (le_div_iff₀ (log_pos (by norm_num : (1:ℝ)<2))).mpr
    rw [one_mul]
    exact log_le_log (by norm_num) nmin
  have bound : √((N:ℝ)/ε) ≤ 2^112 / ε := by
    rw [le_div_iff₀ he, ← Real.sqrt_sq he.le, ← Real.sqrt_mul (by positivity)]
    apply (Real.sqrt_le_iff).mpr
    constructor
    · positivity
    · rw [Real.sqrt_sq he.le, sq, ← mul_assoc,div_mul_cancel₀ _ he.ne']
      have v : (N:ℝ)*ε ≤ N := mul_le_of_le_one_right (by positivity) (by linarith)
      norm_num
      linarith
  have b : 1 / ε ≤ 60 * q := (div_le_div_of_nonneg_right l1 he.le).trans hv'
  rw [div_eq_mul_one_div (2^112:ℝ)] at bound
  linarith

open Circuit Signed Heavy

theorem output_mono {ι : Type} [Fintype ι] (r : ι → ℝ)
    {A B : Set ℝ} (h : A ⊆ B) (x : EuclideanSpace ℂ ι) :
    (born r).amp A x ^ 2 ≤ (born r).amp B x ^ 2 := by
  classical
  change ‖restrictOutput r A x‖^2 ≤ ‖restrictOutput r B x‖^2
  rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq]
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases ha : r i ∈ A
  · simp [restrictOutput,ha,h ha]
  · simp only [restrictOutput,WithLp.ofLp_toLp,ha,ite_false,norm_zero]
    simp

theorem threshold {ι : Type} [Fintype ι] (r : ι → ℝ)
    (v : X → EuclideanSpace ℂ ι) (unit : ∀ x, ‖v x‖ ≤ 1)
    {E F : (X → ℝ) → ℝ} {Y : X → ℝ} {mid : ℝ} (gap : Gap E F Y mid)
    {ε : ℝ} (he : 0 < ε)
    (estimate : ∀ x, accurate (born r) (v x)
      (Concentration.binary ε + ε * Y x) (ε * log 2)) :
    ∃ B : Set ℝ,
      (1:ℝ)/4 ≤ |E (fun x => (born r).amp B (v x) ^ 2) -
                    F (fun x => (born r).amp B (v x) ^ 2)| := by
  let b := Concentration.binary ε + ε * mid
  let B := Set.Ioi b
  have log_bound : ε * log 2 ≤ ε :=
    mul_le_of_le_one_right he.le (by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)])
  refine ⟨B,gap _ (fun _ => sq_nonneg _) ?_ ?_ ?_⟩
  · intro x
    have z := (born r).disjoint B ∅ (by simp) (v x) (unit x)
    exact (le_add_of_nonneg_right (sq_nonneg _)).trans z
  · intro x hx
    refine (estimate x).trans (output_mono _ ?_ _)
    intro y hy
    change b < y
    unfold b
    linarith [hy.1,mul_lt_mul_of_pos_left hx he]
  · intro x hx
    have e := estimate x
    unfold accurate at e
    have d : Disjoint B (Set.Icc (Concentration.binary ε + ε*Y x - ε * log 2)
        (Concentration.binary ε + ε*Y x + ε * log 2)) := by
      apply Set.disjoint_left.mpr
      intro y h1 h2
      change b < y at h1
      unfold b at h1
      linarith [h2.2,mul_lt_mul_of_pos_left hx he]
    linarith [(born r).disjoint _ _ d (v x) (unit x)]

theorem large_step {s q : ℕ} {ε : ℝ} (hn : 2^224 ≤ s+1) (he : 0 < ε)
    (hs : ε ≤ 1/32) (ok : Circuit.possible (s+1+1) ε q) :
    √((((s+1:ℕ):ℝ)+1)/ε) / 2^42 < q := by
  obtain ⟨d,M,correct⟩ := ok
  obtain ⟨a,E,F,A,B,mid,len,mass,real,se,sf,mm,ea,fb,gap⟩ := hard_pair hn
  have ht : ε ≤ 1 := by linarith
  let U := family a len mass he.le ht
  let v := fun x => Heavy.run M.start (layer M (U x)) q
  have unit : ∀ x, ‖v x‖ ≤ 1 := by
    intro x
    suffices ∀ p, ‖Heavy.run M.start (layer M (U x)) p‖ ≤ 1 from this q
    intro p
    induction p with
    | zero => exact M.unit.le
    | succ p ih => rw [Heavy.run,layer_norm]; exact ih
  obtain ⟨D,sep⟩ := threshold M.read v unit gap he (fun x => by
    have hx := correct _ (family_purified a len mass he.le ht x)
    rw [family_entropy] at hx
    exact hx)
  obtain ⟨k5,cut,_⟩ := Fejer.order_scale hn
  exact Fejer.query_scale hn he (query_lower a len mass real he.le ht M q _ _ D
    se sf sq_root mm (ea _) (fb _) k5 cut sep)

theorem necessary {N q : ℕ} {ε : ℝ} (hn : 2^224 < N) (he : 0 < ε)
    (hs : ε ≤ 1/32) (ok : Circuit.possible N ε q) :
    √((N:ℝ)/ε) / 2^42 < q := by
  obtain ⟨s,rfl⟩ : ∃ s, N = s+1+1 := ⟨N-2,by omega⟩
  rw [Nat.cast_add,Nat.cast_one]
  exact large_step (by omega) he hs ok

theorem joint {N q : ℕ} {ε : ℝ} (hn : 2 ≤ N) (he : 0 < ε)
    (hs : ε ≤ 1/32) (ok : Circuit.possible N ε q) :
    √((N:ℝ)/ε) + log N / log 2 / ε ≤ 2^119 * (q:ℝ) :=
  all_sizes hn he hs ok (fun h => FejerSign.necessary h he hs ok)

end Abilitesophi.FejerSign
