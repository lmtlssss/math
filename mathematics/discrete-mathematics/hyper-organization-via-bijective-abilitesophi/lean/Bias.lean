import Concentration
import Mathlib.Data.Fintype.BigOperators

/-! Plug-in entropy in nats for independent finite samples. The count
moments are derived by conditioning on the first draw. Coordinates with
probability zero contribute exactly zero to all three expectations. -/
noncomputable section
namespace Abilitesophi.Bias
open Concentration Finset Real
variable {n l : ℕ} (p : Fin n → ℝ) (hp : ∀ i, 0 ≤ p i) (total : ∑ i, p i = 1)

def count (i : Fin n) (xs : List (Fin n)) : ℝ := xs.count i
def hit (i j : Fin n) : ℝ := if j = i then 1 else 0

theorem add_count (i j : Fin n) (xs : List (Fin n)) :
    count i (j :: xs) = count i xs + hit i j := by
  by_cases h : j = i <;> simp [count,hit,h]

theorem hit_mean (i : Fin n) : (weighted p hp total).E (hit i) = p i := by
  change (∑ j, p j * hit i j) = p i
  simp [hit]

theorem hit_second (i : Fin n) :
    (weighted p hp total).E (fun j => hit i j ^ 2) = p i := by
  have e : (fun j => hit i j ^ 2) = hit i := by
    funext j
    by_cases h : j = i <;> simp [hit,h]
  rw [e,hit_mean]

theorem moments (i : Fin n) (l : ℕ) :
    (iid (weighted p hp total) l).E (count i) = l * p i ∧
    (iid (weighted p hp total) l).E (fun xs => count i xs ^ 2) =
      (l * p i)^2 + l * p i * (1 - p i) := by
  induction l with
  | zero =>
    change count i [] = _ ∧ count i [] ^ 2 = _
    simp [count]
  | succ l ih =>
    let L := weighted p hp total
    let K := iid L l
    have step (j : Fin n) : K.E (fun xs => count i (j :: xs) ^ 2) =
        K.E (fun xs => count i xs ^ 2) + (2 * K.E (count i)) * hit i j + hit i j ^ 2 := by
      have e : (fun xs => count i (j :: xs) ^ 2) = fun xs =>
          (count i xs ^ 2 + (2 * hit i j) * count i xs) + hit i j ^ 2 := by
        funext xs
        rw [add_count]
        ring
      rw [e,K.add,K.add,K.scale,K.const]
      ring
    constructor
    · change L.E (fun j => K.E fun xs => count i (j :: xs)) = _
      simp only [add_count,K.add,K.const,L.add,L.const]
      unfold K L
      rw [ih.1,hit_mean,Nat.cast_succ]
      ring
    · change L.E (fun j => K.E fun xs => count i (j :: xs) ^ 2) = _
      simp only [step,L.add,L.const,L.scale]
      unfold K L
      rw [ih.1,ih.2,hit_mean,hit_second,Nat.cast_succ]
      ring

theorem absent {i : Fin n} (h : p i = 0) (l : ℕ) (g : ℝ → ℝ) :
    (iid (weighted p hp total) l).E (fun xs => g (count i xs)) = g 0 := by
  induction l with
  | zero =>
    change g (count i []) = _
    simp [count]
  | succ l ih =>
    let L := weighted p hp total
    let K := iid L l
    refine Eq.trans ?_ (L.const (g 0))
    change (∑ j, p j * K.E (fun xs => g (count i (j :: xs)))) = ∑ j, p j * g 0
    refine sum_congr rfl fun j _ => ?_
    by_cases e : j = i
    · simp [e,h]
    · unfold K L
      simp only [add_count,hit,ite_eq_right e,add_zero,ih]

def freq (l : ℕ) (i : Fin n) (xs : List (Fin n)) := count i xs / l

theorem freq_mean (i : Fin n) (hl : 0 < l) :
    (iid (weighted p hp total) l).E (freq l i) = p i := by
  have h : 0 < (l:ℝ) := by exact_mod_cast hl
  have e : freq l i = fun xs => (l:ℝ)⁻¹ * count i xs := by
    funext xs
    rw [freq,div_eq_inv_mul]
  rw [e,Law.scale,(moments p hp total i l).1,inv_mul_cancel_left₀ h.ne']

theorem binomial (i : Fin n) (hl : 0 < l) :
    (iid (weighted p hp total) l).E (fun xs => (freq l i xs - p i)^2) =
      p i * (1 - p i) / l := by
  have h : 0 < (l:ℝ) := by exact_mod_cast hl
  have e : (fun xs => (freq l i xs - p i)^2) = fun xs =>
      (l:ℝ)⁻¹ ^ 2 * count i xs ^ 2 + (-2 * p i / l) * count i xs + p i ^ 2 := by
    funext xs
    unfold freq
    ring
  rw [e,Law.add,Law.add,Law.const,Law.scale,Law.scale,
    (moments p hp total i l).1,(moments p hp total i l).2]
  field_simp
  ring

/-- Relative entropy and the quadratic majorant per coordinate. The
zero-mass case vanishes on every draw of positive probability. -/
def rel (a x : ℝ) := x * log (x/a)
def quad (a x : ℝ) := a⁻¹ * (x-a)^2

theorem sandwich {a x : ℝ} (ha : 0 < a) (hx : 0 ≤ x) :
    x + -a ≤ rel a x ∧ rel a x ≤ (x + -a) + quad a x := by
  rcases hx.eq_or_lt with h|h
  · rw [← h]
    constructor
    · simpa [rel] using ha.le
    · unfold rel quad
      simp only [zero_mul,zero_add,zero_sub,neg_sq]
      field_simp
      linarith
  · constructor
    · have k := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos ha h)) h.le
      rw [log_div ha.ne' h.ne',mul_sub x (a/x),mul_div_cancel₀ _ h.ne'] at k
      rw [rel,log_div h.ne' ha.ne']
      linarith
    · exact (mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos h ha)) h.le).trans_eq
        (by unfold quad; field_simp; ring)

theorem rel_eq {a x : ℝ} (ha : 0 < a) (hx : 0 ≤ x) :
    rel a x = (-1) * atom x + (-log a) * x := by
  rcases hx.eq_or_lt with h|h
  · rw [← h]
    simp [rel,atom]
  · rw [rel,log_div h.ne' ha.ne']
    unfold atom
    ring

theorem component (i : Fin n) (hl : 0 < l) :
    let L := iid (weighted p hp total) l
    let f := freq l i
    atom (p i) - L.E (fun xs => atom (f xs)) = L.E (fun xs => rel (p i) (f xs)) ∧
    0 ≤ L.E (fun xs => rel (p i) (f xs)) ∧
    L.E (fun xs => rel (p i) (f xs)) ≤ L.E (fun xs => quad (p i) (f xs)) ∧
    L.E (fun xs => quad (p i) (f xs)) ≤ (1 - p i) / l := by
  intro L f
  have hm : L.E f = p i := freq_mean p hp total i hl
  have hx (xs) : 0 ≤ f xs := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  rcases (hp i).eq_or_lt with h|h
  · have z (g : ℝ → ℝ) : L.E (fun xs => g (f xs)) = g 0 := by
      unfold L f freq
      simpa only [zero_div] using absent p hp total h.symm l (fun x => g (x/l))
    rw [← h,z atom,z (rel 0),z (quad 0)]
    simp [rel,quad,atom]
  have k (xs) := sandwich h (hx xs)
  refine ⟨?_,?_,?_,?_⟩
  · simp_rw [rel_eq h (hx _)]
    rw [Law.add,Law.scale,Law.scale,hm]
    unfold atom
    ring
  · have e := L.mono (fun xs => (k xs).1)
    rw [Law.add,hm,Law.const,add_neg_cancel] at e
    exact e
  · have e := L.mono (fun xs => (k xs).2)
    rw [Law.add,Law.add,hm,Law.const,add_neg_cancel,zero_add] at e
    exact e
  · unfold quad
    rw [Law.scale]
    have sq : L.E (fun xs => (f xs - p i)^2) = p i * (1 - p i) / l :=
      binomial p hp total i hl
    rw [sq,← mul_div_assoc,inv_mul_cancel_left₀ h.ne']

theorem mean_sum {Ω J : Type} (L : Law Ω) (s : Finset J) (g : J → Ω → ℝ) :
    L.E (fun x => ∑ j ∈ s, g j x) = ∑ j ∈ s, L.E (g j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Law.const]
  | @insert i s hi ih =>
    simp only [sum_insert hi,Law.add,ih]

def empirical (l : ℕ) (xs : List (Fin n)) := ∑ i : Fin n, atom ((xs.count i : ℝ)/l)

theorem accounting (hl : 0 < l) :
    let L := iid (weighted p hp total) l
    let D := L.E (fun xs => ∑ i, rel (p i) (freq l i xs))
    let Q := L.E (fun xs => ∑ i, quad (p i) (freq l i xs))
    (∑ i, atom (p i)) - L.E (empirical l) = D ∧
      0 ≤ D ∧ D ≤ Q ∧ Q ≤ ((n:ℝ)-1)/l := by
  intro L D Q
  have e₁ : D = ∑ i, L.E (fun xs => rel (p i) (freq l i xs)) :=
    mean_sum L univ (fun i xs => rel (p i) (freq l i xs))
  have e₂ : Q = ∑ i, L.E (fun xs => quad (p i) (freq l i xs)) :=
    mean_sum L univ (fun i xs => quad (p i) (freq l i xs))
  have e₃ : L.E (empirical l) = ∑ i : Fin n, L.E (fun xs => atom (freq l i xs)) :=
    mean_sum L univ (fun i xs => atom (freq l i xs))
  rw [e₁,e₂,e₃,← sum_sub_distrib]
  refine ⟨sum_congr rfl (fun i _ => (component p hp total i hl).1),
    sum_nonneg (fun i _ => (component p hp total i hl).2.1),
    sum_le_sum (fun i _ => (component p hp total i hl).2.2.1),?_⟩
  refine (sum_le_sum (s:=univ) (fun i _ => (component p hp total i hl).2.2.2)).trans_eq ?_
  simp only [div_eq_mul_inv,← sum_mul,sum_sub_distrib,total]
  simp

theorem bias (hl : 0 < l) :
    let b := (∑ i, atom (p i)) - (iid (weighted p hp total) l).E
      (fun xs => ∑ i : Fin n, atom ((xs.count i:ℝ)/l))
    0 ≤ b ∧ b ≤ ((n:ℝ)-1)/l := by
  obtain ⟨e,h₀,h₁,h₂⟩ := accounting p hp total hl
  exact ⟨h₀.trans e.ge,e.le.trans (h₁.trans h₂)⟩

end Abilitesophi.Bias
