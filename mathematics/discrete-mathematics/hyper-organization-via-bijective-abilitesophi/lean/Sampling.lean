import Concentration
import Heavy
import Mathlib.Tactic.GCongr

noncomputable section
namespace Abilitesophi.Sampling
open Concentration Real Finset
variable {Ω : Type}
def bounded (F : List Ω → ℝ) (n : ℕ) (d : ℝ) :=
  ∀ (xs ys : List Ω) (x y : Ω), xs.length + 1 + ys.length = n →
    F (xs ++ x :: ys) ≤ F (xs ++ y :: ys) + d

theorem monotone (L : Law Ω) (n : ℕ) (f g : List Ω → ℝ)
    (h : ∀ l, l.length = n → f l ≤ g l) : (iid L n).E f ≤ (iid L n).E g := by
  induction n generalizing f g with
  | zero => exact h [] rfl
  | succ n ih =>
    apply L.mono
    intro x
    exact ih (fun l => f (x :: l)) (fun l => g (x :: l))
      (fun l hl => h (x::l) (by simp [hl]))

theorem variance_iid (L : Law Ω) (n : ℕ) (F : List Ω → ℝ) (d : ℝ) (h : bounded F n d) :
    variance (iid L n) F ≤ n * d^2 := by
  induction n generalizing F with
  | zero => simp [variance,iid]
  | succ n ih =>
    let K := iid L n
    let f := fun x l => F (x :: l)
    let m := fun x => K.E (f x)
    have b (x y : Ω) : m x ≤ m y + d := by
      have e := monotone L n (f x) (fun l => f y l + d) (fun l hl =>
        h [] l x y (by simp [hl,add_comm]))
      rw [Law.add,Law.const] at e
      exact e
    have c (x : Ω) : (m x - L.E m)^2 ≤ d^2 := by
      have a := L.mono (f:=fun _ => m x) (g:=fun y => m y + d) (b x)
      have a' := L.mono (f:=m) (g:=fun _ => m x + d) (fun y => b y x)
      rw [L.const,L.add,L.const] at a
      rw [L.const] at a'
      exact sq_le_sq' (by linarith) (by linarith)
    have sub (x : Ω) : variance K (f x) ≤ n * d^2 := by
      apply ih
      intro xs ys i j l
      exact h (x::xs) ys i j (by rw [List.length_cons]; omega)
    have ub (x : Ω) : K.E (fun t => (f x t - L.E m)^2) ≤ (↑n+1) * d^2 := by
      have z := shift K (f x) (-(L.E m)) 1
      simp only [one_mul,one_pow,neg_add_eq_sub] at z
      rw [z]
      change (m x - L.E m)^2 + variance K (f x) ≤ _
      linarith [c x,sub x]
    rw [Nat.cast_succ]
    exact (L.mono (f:=fun x => K.E (fun t => (f x t - L.E m)^2))
      (g:=fun _ => (↑n+1) * d^2) ub).trans_eq (L.const _)

theorem step {l : ℕ} (hl : 0 < l) (j : ℕ) (hj : j < l) :
    |atom (((j:ℝ)+1)/l) - atom ((j:ℝ)/l)| ≤ (1+log l)/l := by
  have p : 0 < (l:ℝ) := by positivity
  have l1 : 1 ≤ (l:ℝ) := by exact_mod_cast hl
  have h0 := log_nonneg l1
  have u : (j:ℝ)+1 ≤ l := by exact_mod_cast hj
  by_cases h : j = 0
  · subst j
    simp [atom,abs_mul,abs_of_nonneg h0]
    field_simp
    linarith
  have j1 : 1 ≤ (j:ℝ) := by exact_mod_cast (show 1 ≤ j by omega)
  have x : 0 < (j:ℝ)/l := by positivity
  have y : 0 < ((j:ℝ)+1)/l := by positivity
  have g : log (((j:ℝ)+1)/l) ≤ 0 := log_nonpos y.le ((div_le_one p).mpr u)
  have v : -log l ≤ log ((j:ℝ)/l) := by
    rw [log_div (by positivity) p.ne']
    linarith [log_nonneg j1]
  have a := Heavy.kl_piece x y
  have b := Heavy.kl_piece y x
  rw [abs_le]
  unfold atom
  have t : (1+log l)/(l:ℝ) = 1/l + (1/l)*log l := by ring
  rw [t]
  rw [add_div] at a b g ⊢
  constructor <;> linarith [one_div_pos.mpr p,mul_nonpos_of_nonneg_of_nonpos (one_div_pos.mpr p).le g,
    mul_le_mul_of_nonneg_left v (one_div_pos.mpr p).le,
    mul_nonneg (one_div_pos.mpr p).le h0]

variable [Fintype Ω] [DecidableEq Ω]
def empirical (l : ℕ) (xs : List Ω) :=
   ∑ i, atom ((xs.count i:ℝ)/l)

theorem insertion {l : ℕ} (hl : 0 < l) (xs ys : List Ω) (x : Ω)
    (len : xs.length + 1 + ys.length = l) :
    |empirical l (xs ++ x :: ys) - empirical l (xs ++ ys)| ≤ (1+log l)/l := by
  unfold empirical
  rw [← sum_sub_distrib, sum_eq_single x]
  · have h : (xs ++ ys).count x < l := by
      have u := List.count_le_length (a:=x) (l:=xs ++ ys)
      rw [List.length_append] at u
      omega
    have eq : (xs ++ x :: ys).count x = (xs ++ ys).count x + 1 := by
      simp [List.count_append,add_assoc]
    rw [eq,Nat.cast_add,Nat.cast_one]
    exact step hl _ h
  · intro i _ hi
    simp [List.count_append,Ne.symm hi]
  · simp

theorem variance_empirical (L : Law Ω) {l : ℕ} (hl : 0 < l) :
    variance (iid L l) (empirical l) ≤ 4 * (1 + log l)^2 / l := by
  have c : bounded (empirical (Ω:=Ω) l) l (2*((1+log l)/l)) := by
    intro xs ys x y h
    obtain ⟨_,a⟩ := abs_le.mp (insertion hl xs ys x h)
    obtain ⟨b,_⟩ := abs_le.mp (insertion hl xs ys y h)
    linarith
  apply (variance_iid L _ _ _ c).trans_eq
  have p : (l:ℝ) ≠ 0 := by positivity
  field_simp
  ring

end Abilitesophi.Sampling
