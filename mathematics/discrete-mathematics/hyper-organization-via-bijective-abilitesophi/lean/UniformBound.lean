import Implement
import Budget
import General
import FejerFinite

/-! Joint minimax statement with the same query count and circuit model for both bounds.
A controlled query applies the forward, inverse or identity branch on each workspace row.
The circuit can depend on the finite dimensions. Its query budget depends only on N and ε. -/
noncomputable section
namespace Abilitesophi
open Circuit Bridge Relative Real

def feasible (N : ℕ) (hn : 2 ≤ N) (ε : ℝ) (q : ℕ) : Prop :=
  ∀ d : ℕ, ∀ hd : 0 < d,
    ∃ (A : Type) (_ : Fintype A) (M : Machine A (Full N d)) (k : ℕ), k ≤ q ∧
      ∀ U : Gate (Full N d), fullPurified hn hd U →
        success M U k (fullEntropy hn hd U) ε

theorem required {N q : ℕ} (hn : 2 ≤ N) {ε : ℝ} (he : 0 < ε) (hs : ε ≤ 1/32)
    (ok : feasible N hn ε q) : price N ε ≤ 2^119 * (q:ℝ) := by
  obtain ⟨A,fin,M,k,le,h⟩ := ok N (by omega)
  exact (FejerSign.joint hn he hs (squarePossible hn M h)).trans
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr le) (by positivity))

def cap (N : ℕ) (ε : ℝ) := ⌊60000000 * price N ε⌋₊ + 1

theorem sufficient {N : ℕ} (hn : 2 ≤ N) {ε : ℝ} (he : 0 < ε) (hs : ε ≤ 1/32) :
    feasible N hn ε (cap N ε) := by
  intro d hd
  have hnr : 2 ≤ (N:ℝ) := by exact_mod_cast hn
  let e := fullEnc hn hd
  let z : Full N d := (⟨0,by omega⟩, ⟨0,hd⟩)
  obtain ⟨m, hm, D, w, hw, hD, ht, good⟩ :=
    estimate _ (fullBlank hn hd) hnr he hs
  have comp (O : Gate (Full N d)) : entropyOf (Pack.lift e O (e (fullZero hn hd))) =
      fullEntropy hn hd O := by
    change entropyOf (e (O (e.symm (e _)))) = _
    rw [e.symm_apply_apply]
    exact fullAgree hn hd O
  obtain ⟨M,ok⟩ := Pack.compile D e z (4*log N) hm w hw (fullEntropy hn hd) (ε:=ε)
    (fun O => by
      have h := (good (Pack.lift e O)).2
      rw [← comp O]
      exact h)
  refine ⟨Pack.Mem D,inferInstance,M,D.T+1,Nat.succ_le_succ ?_,fun O _ => ok O⟩
  exact Nat.le_floor ((hD.le).trans (budget hnr he hs ht))

theorem cap_le {N : ℕ} (hn : 2 ≤ N) {ε : ℝ} (he : 0 < ε) (hs : ε ≤ 1/32) :
    (cap N ε:ℝ) ≤ 60000001 * price N ε := by
  have hl := log_pos (by norm_num : (1:ℝ) < 2)
  have hl' : log 2 ≤ log N := log_le_log (by norm_num) (by exact_mod_cast hn)
  have h : 1 ≤ log N / log 2 / ε :=
    (le_div_iff₀ he).mpr ((show 1 * ε ≤ 1 by linarith).trans ((one_le_div hl).mpr hl'))
  have p : 1 ≤ price N ε := by unfold price; linarith [Real.sqrt_nonneg ((N:ℝ)/ε)]
  rw [cap,Nat.cast_add,Nat.cast_one]
  linarith [Nat.floor_le (show 0 ≤ 60000000 * price N ε by linarith)]

open scoped Classical in
def complexity {N : ℕ} (hn : 2 ≤ N) {ε : ℝ} (he : 0 < ε) (hs : ε ≤ 1/32) :=
  Nat.find (show ∃ q, feasible N hn ε q from ⟨_, sufficient hn he hs⟩)

theorem tight {N : ℕ} (hn : 2 ≤ N) {ε : ℝ} (he : 0 < ε) (hs : ε ≤ 1/32) :
    price N ε / 2^119 ≤ (complexity hn he hs:ℝ) ∧
    (complexity hn he hs:ℝ) ≤ 60000001 * price N ε := by
  classical
  have ex : ∃ q, feasible N hn ε q := ⟨_, sufficient hn he hs⟩
  constructor
  · rw [div_le_iff₀ (by positivity),mul_comm]
    exact required hn he hs (Nat.find_spec ex)
  · exact (Nat.cast_le.mpr (Nat.find_min' ex (sufficient hn he hs))).trans (cap_le hn he hs)

end Abilitesophi
