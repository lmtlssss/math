import Switch
import Double
import UniformBound

/-! Worst-case joint bound when a query is an unconditional application of U or
its inverse. The fixed gates and workspace are arbitrary and finite. The proof
of the lower estimate also works with forward, inverse and idle controls. -/
noncomputable section
namespace Abilitesophi.Plain
open Circuit Bridge Relative Double Real

def valid (N : ℕ) (hn : 2 ≤ N) (ε : ℝ) (q : ℕ) : Prop :=
  ∀ d : ℕ, ∀ hd : 0 < d,
    ∃ (A : Type) (_ : Fintype A) (M : Machine A (Full N d)) (k : ℕ), straight M ∧ k ≤ q ∧
      ∀ U : Gate (Full N d), fullPurified hn hd U →
        success M U k (fullEntropy hn hd U) ε

theorem lower {N q : ℕ} (hn : 2 ≤ N) {ε : ℝ} (he : 0 < ε) (hs : ε ≤ 1/32)
    (ok : valid N hn ε q) : price N ε ≤ 2^119 * (q:ℝ) := by
  apply required hn he hs
  intro d hd
  obtain ⟨A,fin,M,k,_,le,h⟩ := ok d hd
  exact ⟨A,fin,M,k,le,h⟩

theorem upper {N : ℕ} (hn : 2 ≤ N) {ε : ℝ} (he : 0 < ε) (hs : ε ≤ 1/32) :
    valid N hn ε (2 * cap N ε) := by
  intro d hd
  have hnr : 2 ≤ (N:ℝ) := by exact_mod_cast hn
  let e := dblEnc hn hd
  let z : Full N d := (⟨0,by omega⟩, ⟨0,hd⟩)
  obtain ⟨m,hm,D,w,hw,hD,ht,good⟩ := estimate _ (dblBlank hn hd) hnr he hs
  let val := fun V : Gate (Full N d × Full N d) => entropyOf (e (V (dblZero hn hd)))
  obtain ⟨M,ok⟩ := Pack.compile D e (z,z) (4*log N) hm w hw val (ε:=ε) (fun V => by
    have h : entropyOf (Pack.lift e V (e (dblZero hn hd))) = val V := by
      change entropyOf (e (V (e.symm (e _)))) = _
      rw [e.symm_apply_apply]
    rw [← h]
    exact (good (Pack.lift e V)).2)
  refine ⟨Pack.Mem D × Full N d,inferInstance,direct M (D.T+1),2*(D.T+1),paid _ _,
    Nat.mul_le_mul_left _ (Nat.succ_le_succ ?_),fun U _ => ?_⟩
  · exact Nat.le_floor ((hD.le).trans (budget hnr he hs ht))
  · rw [transfer_success,← dblAgree hn hd U]
    exact ok (both U)

open scoped Classical in
def complexity {N : ℕ} (hn : 2 ≤ N) {ε : ℝ} (he : 0 < ε) (hs : ε ≤ 1/32) :=
  Nat.find (show ∃ q, valid N hn ε q from ⟨_, upper hn he hs⟩)

/-- The exact minimax cost is bounded within absolute constants in both variables. -/
theorem tight {N : ℕ} (hn : 2 ≤ N) {ε : ℝ} (he : 0 < ε) (hs : ε ≤ 1/32) :
    price N ε / 2^119 ≤ (complexity hn he hs:ℝ) ∧
    (complexity hn he hs:ℝ) ≤ 120000002 * price N ε := by
  classical
  have ex : ∃ q, valid N hn ε q := ⟨_, upper hn he hs⟩
  constructor
  · rw [div_le_iff₀ (by positivity),mul_comm]
    exact lower hn he hs (Nat.find_spec ex)
  · apply (Nat.cast_le.mpr (Nat.find_min' ex (upper hn he hs))).trans
    rw [Nat.cast_mul,Nat.cast_ofNat]
    linarith [cap_le hn he hs]

theorem shannon {N : ℕ} (hn : 2 ≤ N) {ε : ℝ} (he : 0 < ε) (hs : ε ≤ 1/32) :
    (√((N:ℝ)/ε) + log N / ε) / 2^119 ≤ (complexity hn he hs:ℝ) ∧
    (complexity hn he hs:ℝ) ≤ 240000004 * (√((N:ℝ)/ε) + log N / ε) := by
  have hl := Gram.half_log N (by exact_mod_cast hn)
  have h₂ := Gram.half_log 2 le_rfl
  have hp := log_pos (by norm_num : (1:ℝ) < 2)
  have a : log N ≤ log N / log 2 :=
    (le_div_iff₀ hp).mpr (mul_le_of_le_one_right (by linarith)
      (by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]))
  have b : log N / log 2 ≤ 2 * log N :=
    (div_le_iff₀ hp).mpr (by nlinarith)
  obtain ⟨lo,hi⟩ := tight hn he hs
  unfold price at lo hi
  have c := div_le_div_of_nonneg_right a he.le
  have d := div_le_div_of_nonneg_right b he.le
  rw [mul_div_assoc] at d
  constructor
  · exact le_trans (div_le_div_of_nonneg_right (add_le_add_right c _) (by positivity)) lo
  · linarith [Real.sqrt_nonneg ((N:ℝ)/ε)]
end Abilitesophi.Plain
