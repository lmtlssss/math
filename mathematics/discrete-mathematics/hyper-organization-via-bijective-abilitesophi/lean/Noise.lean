import Concentration
import Mathlib.Data.Fintype.BigOperators

noncomputable section
namespace Abilitesophi.Noise
open Concentration Real

def flipLaw {e : ℝ} (h : 0 ≤ e) (g : e ≤ 1) : Law Bool :=
  weighted (fun b => if b then e else 1-e)
    (fun b => by cases b <;> simp <;> linarith)
    (by simp)

def sign (b : Bool) : ℝ := if b then -1 else 1
def parity : List Bool → Bool
  | [] => false
  | b :: xs => xor b (parity xs)

theorem multiply (a b : Bool) : sign (xor a b) = sign a * sign b := by
  cases a <;> cases b <;> norm_num [sign]

variable {e : ℝ} (h : 0 ≤ e) (g : e ≤ 1)

theorem repeated (m : ℕ) :
    (iid (flipLaw h g) m).E (fun bs => sign (parity bs)) = (1-2*e)^m := by
  induction m with
  | zero => simp [iid,parity,sign]
  | succ n ih =>
    simp only [iid,parity,multiply,Law.scale,ih]
    change (∑ b, (if b then e else 1-e) * (sign b * (1-2*e)^n)) = _
    simp [sign,pow_succ]
    ring

theorem wires (m : ℕ) (p : Law Bool) :
    p.E (fun a => (iid (flipLaw h g) m).E
      (fun bs => sign (xor a (parity bs)))) = p.E sign * (1-2*e)^m := by
  simp_rw [multiply,Law.scale,repeated]
  simp_rw [mul_comm (sign _), Law.scale, mul_comm ((1-2*e)^m)]

theorem answer (p : Law Bool) :
    p.E (fun a => (iid (flipLaw h g) 1).E
      (fun bs => sign (xor a (parity bs)))) = p.E sign * (1-2*e) := by
  rw [wires,pow_one]

theorem distinction {m : ℕ} (hm : 1 < m) {α : ℝ} (ha : α ≠ 0)
    (hp : 0 < e) (hs : e < 1/2) :
    |α*(1-2*e)^m| < |α*(1-2*e)| := by
  have p : 0 < 1-2*e := by linarith
  rw [abs_mul,abs_mul,abs_of_pos (pow_pos p _),abs_of_pos p]
  apply mul_lt_mul_of_pos_left _ (abs_pos.mpr ha)
  obtain ⟨k,rfl⟩ : ∃ k, m = k+1 := ⟨m-1, by omega⟩
  rw [pow_succ]
  exact mul_lt_of_lt_one_left p (pow_lt_one₀ p.le (by linarith) (by omega))

theorem total {I : Type} [Fintype I] (marginal : I → ℝ) (whole : ℝ) :
    (Fintype.card I:ℝ) - whole =
    (∑ i, (1 - marginal i)) + ((∑ i, marginal i) - whole) := by
  simp [Finset.sum_sub_distrib]


end Abilitesophi.Noise
