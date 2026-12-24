import Coherent
import Rigidity
import Flux
import RingWalk
import Coin

/-!
# Escape on the full line

A window can depend on the observation time. It linearly combines
translations of the initial contact without increasing its norm. A window
focused on any one relative configuration reads the whole probability
of its translates as one amplitude. Pass to a pointwise subsequence
of the combined states at every integer time offset.
-/
noncomputable section
open Finset Filter Topology
namespace Thread
variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]

def clock (t : ℕ) (s : ℤ) : ℕ := ((t : ℤ) + s).toNat

theorem clock_top {r : ℕ → ℕ} (h : Tendsto r atTop atTop) (s : ℤ) :
    Tendsto (fun j => clock (r j) s) atTop atTop := by
  refine tendsto_atTop.2 fun k => ?_
  filter_upwards [h.eventually (eventually_ge_atTop (k+s.natAbs))] with j hj
  unfold clock
  omega

variable (A : Law ι) (b : Bool)
theorem Law.suborbit (hk : 2 ≤ Fintype.card ι) {r : ℕ → ℕ} (hr : Tendsto r atTop atTop)
    (v : ℕ → Window) (x₀ : ι → ℤ) (c₀ : ι → Bool) :
    ∃ φ : ℕ → ℕ, Tendsto (fun j => (v (φ j)).apply (A.run b (r (φ j))) x₀ c₀)
      atTop (𝓝 0) := by
  classical
  let W (j : ℕ) (p : ℤ × Basis ι) :=
    (v j).apply (A.run b (clock (r j) p.1)) p.2.1 p.2.2
  have compact : IsCompact {g : ℤ × Basis ι → ℂ | ∀ p, g p ∈ Metric.closedBall (0 : ℂ) 1} :=
    isCompact_pi_infinite (fun _ => isCompact_closedBall _ _)
  have inside (j : ℕ) : W j ∈ {g : ℤ × Basis ι → ℂ | ∀ p, g p ∈ Metric.closedBall (0 : ℂ) 1} := by
    intro p
    rw [Metric.mem_closedBall,dist_zero_right]
    obtain ⟨hf,hu⟩ := (v j).total A b (clock (r j) p.1)
    have h : ‖W j p‖^2 ≤ 1 := (hf.coord p.2.1 p.2.2).trans hu
    nlinarith
  obtain ⟨Z,_,φ,hφ,hZ⟩ := compact.tendsto_subseq inside
  let z (s : ℤ) (x : ι → ℤ) (c : ι → Bool) := Z (s,x,c)
  let w (s : ℤ) := A.out (z s)
  let T (s : ℤ) (j : ℕ) := clock (r (φ j)) s
  let V := fun j => v (φ j)
  let F (s : ℤ) (j : ℕ) := (V j).apply (A.run b (T s j))
  have top (s : ℤ) : Tendsto (T s) atTop atTop :=
    clock_top (hr.comp hφ.tendsto_atTop) s
  have hz (s : ℤ) (x : ι → ℤ) (c : ι → Bool) :
      Tendsto (fun j => F s j x c) atTop (𝓝 (z s x c)) :=
    tendsto_pi_nhds.mp hZ (s,x,c)
  have hw (s : ℤ) (x : ι → ℤ) (c : ι → Bool) :
      Tendsto (fun j => A.out (F s j) x c) atTop (𝓝 (w s x c)) := by
    have h : Tendsto (fun j => F s j x) atTop (𝓝 (z s x)) := tendsto_pi_nhds.mpr (hz s x)
    exact tendsto_pi_nhds.mp (((A.cont x).tendsto _).comp h) c
  have step (s : ℤ) (x : ι → ℤ) (c : ι → Bool) :
      z (s+1) (move x c) c = w s x c := by
    apply tendsto_nhds_unique (hz _ _ _)
    apply (hw s x c).congr'
    filter_upwards [(hr.comp hφ.tendsto_atTop).eventually (eventually_ge_atTop s.natAbs)] with j hj
    have he : T (s+1) j = T s j + 1 := by
      change s.natAbs ≤ r (φ j) at hj
      unfold T clock
      omega
    simp only [F,he,Window.step]
  have finite (s : ℤ) (c : ι → Bool) : Summable fun x => ‖w s x c‖ ^ 2 := by
    apply summable_of_sum_le (c := 1) (fun x => sq_nonneg _)
    intro S
    apply le_of_tendsto (tendsto_finsetSum S (fun x _ => (hw s x c).norm.pow 2))
    apply Eventually.of_forall
    intro j
    have h : FS (F s j) ∧ energy (F s j) ≤ 1 := (V j).total A b (T s j)
    exact ((A.fs_out h.1).cut (fun x => (x,c)) (fun _ _ e => congrArg Prod.fst e) S).trans
      ((A.energy_out h.1).le.trans h.2)
  have lone (s : ℤ) (x : ι → ℤ) (c : ι → Bool) (i : ι)
      (hi : ∀ j, j ≠ i → x i < x j) (hc : ∃ j, c j = true) : z s x c = 0 ∧ w s x c = 0 := by
    obtain ⟨j,hj⟩ := Fintype.exists_ne_of_one_lt_card hk i
    obtain ⟨hl,hr'⟩ := (A.flow b).lone hj hi hc
    refine ⟨tendsto_nhds_unique (hz _ _ _) (Window.vanish V (A.flow b).ff (top s) hl),?_⟩
    apply tendsto_nhds_unique (hw _ _ _)
    simp only [F,Window.out]
    exact Window.vanish V (A.flow b).fg (top s) hr'
  have right (s : ℤ) (x : ι → ℤ) (c : ι → Bool) (i : ι)
      (hi : ∀ j, j ≠ i → x j < x i) (hc : c i = false) : z s x c = 0 := by
    obtain ⟨j,hj⟩ := Fintype.exists_ne_of_one_lt_card hk i
    have hl := ((A.flow b).rightLone hj hi hc).1
    exact tendsto_nhds_unique (hz _ _ _) (Window.vanish V (A.flow b).ff (top s) hl)
  let u : Orbit ι := ⟨z,w,step,finite,fun s x => A.nz x (z s x),
    fun s x S a => A.rigid x S a (z s x),lone,right⟩
  have he : z 0 x₀ c₀ = 0 := congrFun (u.zero hk 0 x₀) c₀
  have h := hz 0 x₀ c₀
  rw [he] at h
  exact ⟨φ,by simpa only [F,V,T,clock,add_zero,Int.toNat_natCast] using h⟩

theorem Law.escape (hk : 2 ≤ Fintype.card ι) (x : ι → ℤ) (c : ι → Bool) :
    Tendsto (fun t => mass (A.run b t) x c) atTop (𝓝 0) := by
  by_contra hn
  rw [Metric.tendsto_atTop] at hn
  push Not at hn
  obtain ⟨ε,hε,h⟩ := hn
  choose r hr hd using h
  have ht : Tendsto r atTop atTop := tendsto_atTop_mono hr tendsto_id
  obtain ⟨φ,hφ⟩ := A.suborbit b hk ht (fun j => A.focus b x c (r j)) x c
  simp only [A.readout] at hφ
  obtain ⟨j,hj⟩ := ((Metric.tendsto_atTop.mp hφ) ε hε)
  have he := hj j le_rfl
  have he' := hd (φ j)
  simp only [dist_zero_right,Complex.norm_real] at he he'
  exact (not_lt_of_ge he') he

omit [Nonempty ι] in
def walkLaw (ι : Type) [Fintype ι] [DecidableEq ι] {n q : ℕ} (hn : 3 ≤ n)
    (hq : q = 1 ∨ q = 2) (hl : Fintype.card ι < n) : Law ι where
  C := coin n q
  zero := coin_zero n q
  norm := coin_norm n q
  add := coin_add n q
  smul := coin_smul n q
  cont := coin_continuous n q
  trans x a := coin_congr n q (by intros; simp [tr])
  single _ _ h := coin_singleton n q h
  rigid _ s _ _ hs hm hi ho := by
    have he := coin_rigid hn hq hs hm (lt_of_le_of_lt (card_le_univ s) hl) hi ho
    exact ⟨he.1,he.2.1⟩

open scoped Classical in
theorem line_loss (ι : Type) [Fintype ι] [DecidableEq ι]
    {n q : ℕ} (hn : 3 ≤ n) (hq : q = 1 ∨ q = 2)
    (hk : 2 ≤ Fintype.card ι) (hl : Fintype.card ι < n) (D : ℕ) (b : Bool) :
    Tendsto (fun t => ∑' p : (ι → ℤ) × (ι → Bool),
      if nearLine D p.1 then ‖evolve hop (coin n q) (startAt ι (0 : ℤ) b) t p.1 p.2‖ ^ 2
      else 0) atTop (𝓝 0) := by
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  let L := walkLaw ι hn hq hl
  exact diameter_limit (f := L.run b) (fun t => (L.unit b t).1) (L.escape b hk) D

end Thread
