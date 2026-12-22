import Sampling
noncomputable section
namespace Abilitesophi.Retry
open Concentration
variable {Ω : Type}

def collect (L : Law Ω) (p : ℝ) : ℕ → ℕ → (List Ω → ℝ) → ℝ
  | _, 0, F => F []
  | 0, _+1, _ => 0
  | n+1, l+1, F => p * L.E (fun x => collect L p n l (fun xs => F (x::xs))) +
     (1-p) * collect L p n (l+1) F

theorem nonneg (L : Law Ω) {p : ℝ} (hp : 0 ≤ p) (hu : p ≤ 1)
    (n l : ℕ) (F : List Ω → ℝ) (h : ∀ x, 0 ≤ F x) : 0 ≤ collect L p n l F := by
  induction n generalizing l F with
  | zero => cases l <;> simp [collect,h]
  | succ n ih =>
    cases l with
    | zero => exact h []
    | succ l =>
      rw [collect]
      apply add_nonneg _ (mul_nonneg (sub_nonneg.mpr hu) (ih _ _ h))
      apply mul_nonneg hp
      exact (L.const 0).ge.trans (L.mono fun x => ih _ _ (fun xs => h (x::xs)))

theorem cost (L : Law Ω) {p : ℝ} (hp : 1/2 ≤ p) (hu : p ≤ 1)
    (n l : ℕ) (F : List Ω → ℝ) (h : ∀ x, 0 ≤ F x) (g : ∀ x, F x ≤ 1) :
    (iid L l).E F ≤ collect L p n l F + 2*l/(n+1:ℝ) := by
  induction n generalizing l F with
  | zero =>
    cases l with
    | zero => simp [iid,collect]
    | succ l =>
      have b := ((iid L (l+1)).mono g).trans_eq ((iid L (l+1)).const 1)
      rw [collect,Nat.cast_zero,Nat.cast_succ]
      linarith [Nat.cast_nonneg (α:=ℝ) l]
  | succ n ih =>
    cases l with
    | zero => simp [iid,collect]
    | succ l =>
      by_cases hsmall : (n:ℝ)+2 ≤ 2*((l:ℝ)+1)
      · apply (((iid L (l+1)).mono g).trans_eq ((iid L (l+1)).const 1)).trans
        apply le_add_of_nonneg_of_le (nonneg L (by linarith) hu _ _ _ h)
        rw [Nat.cast_succ,Nat.cast_succ,le_div_iff₀ (by positivity)]
        linarith
      have a := L.mono (f:=fun x => (iid L l).E (fun xs => F (x::xs)))
        (g:=fun x => collect L p n l (fun xs => F (x::xs)) + 2*l/(n+1:ℝ))
        (fun x => ih l _ (fun xs => h _) (fun xs => g _))
      rw [L.add,L.const] at a
      have b := ih (l+1) F h g
      change (iid L (l+1)).E F ≤ _ at a
      have a' := mul_le_mul_of_nonneg_left a (by linarith : 0 ≤ p)
      have b' := mul_le_mul_of_nonneg_left b (sub_nonneg.mpr hu)
      rw [collect,Nat.cast_succ,Nat.cast_succ]
      rw [Nat.cast_succ] at b'
      have w : (2*((l:ℝ)+1)-2*p)/(n+1:ℝ) ≤ 2*((l:ℝ)+1)/((n:ℝ)+1+1) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [Nat.cast_nonneg (α:=ℝ) n]
      have w' : p * (2*l/(n+1:ℝ)) + (1-p)*(2*((l:ℝ)+1)/(n+1:ℝ))
          ≤ 2*((l:ℝ)+1)/((n:ℝ)+1+1) := by
        exact le_trans (le_of_eq (by ring)) w
      linarith only [w',a',b']
end Abilitesophi.Retry
