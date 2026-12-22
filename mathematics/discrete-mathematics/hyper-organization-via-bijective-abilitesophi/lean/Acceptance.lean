import Sampling
import Bias

/-! A fixed sample budget gives probability at least five sixths of
estimating Shannon entropy to the prescribed additive error in nats. -/
noncomputable section
namespace Abilitesophi.Acceptance
open Concentration Real

theorem from_moments {Ω : Type} (L : Law Ω) (f : Ω → ℝ) {s c : ℝ}
    (hc : 0 < c) (hb : 0 ≤ s - L.E f ∧ s - L.E f ≤ c/2)
    (hv : variance L f ≤ c^2/24) :
    5/6 ≤ L.E (fun x => if |f x - s| ≤ c then (1:ℝ) else 0) := by
  let good := fun x => if |f x - s| ≤ c then (1:ℝ) else 0
  have point (x) : c^2 ≤ c^2 * good x + 4 * (f x - L.E f)^2 := by
    unfold good
    split
    · nlinarith [sq_nonneg (f x - L.E f)]
    next bad =>
      have far : c/2 ≤ |f x - L.E f| := by
        by_contra! near
        obtain ⟨lo,hi⟩ := abs_lt.mp near
        exact bad (abs_le.mpr ⟨by linarith [hb.1,hb.2],by linarith [hb.1,hb.2]⟩)
      have sq := pow_le_pow_left₀ (by linarith : 0 ≤ c/2) far 2
      rw [sq_abs] at sq
      linarith
  have expectation := L.mono (f:=fun _ => c^2)
    (g:=fun x => c^2 * good x + 4 * (f x - L.E f)^2) point
  rw [L.const,L.add,L.scale,L.scale] at expectation
  change 5/6 ≤ L.E good
  apply (mul_le_mul_iff_right₀ (sq_pos_of_pos hc)).mp
  unfold variance at hv
  linarith

theorem success {n l : ℕ} (p : Fin n → ℝ) (hp : ∀ i, 0 ≤ p i) (total : ∑ i, p i = 1)
    {c : ℝ} (hc : 0 < c) (hl : 0 < l) (hb : ((n:ℝ)-1)/l ≤ c/2)
    (hv : 4*(1 + log l)^2/l ≤ c^2/24) :
    5/6 ≤ (iid (weighted p hp total) l).E
      (fun xs => if |Sampling.empirical l xs - ∑ i, atom (p i)| ≤ c then (1:ℝ) else 0) := by
  obtain ⟨down,up⟩ := Bias.bias p hp total hl
  exact from_moments _ (Sampling.empirical l) hc ⟨down,up.trans hb⟩
    ((Sampling.variance_empirical (weighted p hp total) hl).trans hv)

end Abilitesophi.Acceptance
