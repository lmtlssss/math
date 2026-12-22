import Moment
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

noncomputable section
namespace Abilitesophi.Grid
open Finset Abilitesophi.Moment

variable {ζ : ℂ} {D : ℕ}

/-- Orthogonality of two columns below the period. -/
theorem orth (h : IsPrimitiveRoot ζ D) (hd : 0 < D) {a b : ℕ} (ha : a < D) (hb : b < D) :
    ∑ t ∈ range D, (ζ^a / ζ^b)^t = if a = b then (D:ℂ) else 0 := by
  have nz := h.ne_zero hd.ne'
  split
  next e => simp [e, div_self (pow_ne_zero b nz)]
  next e =>
    have q : ζ^a / ζ^b ≠ 1 := by
      intro he
      exact e (h.pow_inj ha hb ((div_eq_one_iff_eq (pow_ne_zero b nz)).mp he))
    apply (mul_eq_zero.mp ?_).resolve_right (sub_ne_zero.mpr q)
    rw [geom_sum_mul, div_pow, pow_right_comm ζ a D, pow_right_comm ζ b D, h.pow_eq_one]
    simp

theorem triangle (m k : ℕ) :
    (∑ u ∈ range m, ∑ v ∈ range m, if u+k = v then (D:ℂ) else 0) =
      ↑(m-k) * (D:ℂ) := by
  simp only [sum_ite_eq,mem_range]
  have h : ∀ u : ℕ, u + k < m ↔ u < m - k := by intro u; omega
  simp_rw [h, ← sum_filter]
  have e : (range m).filter (fun i => i < m-k) = range (m-k) := by
    ext i
    simp only [mem_filter, mem_range]
    omega
  rw [e, sum_const,card_range,nsmul_eq_mul]

def A (ζ : ℂ) (m D : ℕ) (f : ℕ → ℂ) :=
  (∑ u ∈ range m, ∑ v ∈ range m, ∑ t ∈ range D, (ζ^u / ζ^v)^t * f t) /
    ((m:ℂ) * D)

def grid (ζ : ℂ) (m D : ℕ) : Law ℕ ℂ where
  E := A ζ m D
  sub f g := by simp only [A, mul_sub, sum_sub_distrib,sub_div]
  scale b f := by
    simp only [A, mul_left_comm _ b, ← mul_sum, mul_div_assoc]

theorem positive (h : IsPrimitiveRoot ζ D) (hd : 0 < D) {m k : ℕ} (hs : m+k ≤ D) :
    A ζ m D (fun t => (ζ ^ k)^t) = (↑(m-k) : ℂ) / m := by
  unfold A
  have aux (u v t : ℕ) : (ζ^u / ζ^v)^t * (ζ^k)^t = (ζ^(u+k) / ζ^v)^t := by
    rw [← mul_pow, pow_add, div_mul_eq_mul_div]
  simp_rw [aux]
  have he : (∑ u ∈ range m, ∑ v ∈ range m, ∑ t ∈ range D, (ζ^(u+k) / ζ^v)^t) =
      ∑ u ∈ range m, ∑ v ∈ range m, if u+k = v then (D:ℂ) else 0 := by
    refine sum_congr rfl fun u hu => sum_congr rfl fun v hv => ?_
    rw [mem_range] at hu hv
    exact orth h hd (by omega) (by omega)
  rw [he, triangle, mul_div_mul_right _ _ (Nat.cast_ne_zero.mpr hd.ne')]

theorem negative (h : IsPrimitiveRoot ζ D) (hd : 0 < D) {m k : ℕ} (hs : m+k ≤ D) :
    A ζ m D (fun t => ((ζ ^ k)⁻¹)^t) = (↑(m-k) : ℂ) / m := by
  unfold A
  have aux (u v t : ℕ) :
      (ζ^u / ζ^v)^t * ((ζ^k)⁻¹)^t = (ζ^u / ζ^(v+k))^t := by
    rw [← mul_pow, pow_add, div_eq_mul_inv,div_eq_mul_inv,mul_inv_rev,mul_assoc,mul_comm (ζ^k)⁻¹]
  simp_rw [aux]
  rw [sum_comm]
  have he : (∑ v ∈ range m, ∑ u ∈ range m, ∑ t ∈ range D, (ζ^u / ζ^(v+k))^t) =
      ∑ v ∈ range m, ∑ u ∈ range m, if v+k = u then (D:ℂ) else 0 := by
    refine sum_congr rfl fun v hv => sum_congr rfl fun u hu => ?_
    rw [mem_range] at hu hv
    rw [orth h hd (a:=u) (b:=v+k) (by omega) (by omega)]
    by_cases e : u = v+k
    · simp [e]
    · simp [e, Ne.symm e]
  rw [he, triangle, mul_div_mul_right _ _ (Nat.cast_ne_zero.mpr hd.ne')]

def C (ζ : ℂ) (k t : ℕ) := ((ζ^k)^t + ((ζ^k)⁻¹)^t)/2

theorem cosine (h : IsPrimitiveRoot ζ D) (hd : 0 < D) {m k : ℕ} (hs : m+k ≤ D) :
    (grid ζ m D).E (C ζ k) = (↑(m-k) : ℂ) / m := by
  have e : C ζ k = (fun t => (2:ℂ)⁻¹ * ((ζ^k)^t + ((ζ^k)⁻¹)^t)) := by
    funext t
    rw [C, div_eq_inv_mul]
  rw [e, Law.scale, Law.add]
  change (2:ℂ)⁻¹ * (A ζ m D _ + A ζ m D _) = _
  rw [positive h hd hs, negative h hd hs]
  ring

def mixture (L : Law ℕ ℂ) : Law ℕ ℂ where
  E f := (f 0 + L.E f)/2
  sub f g := by rw [L.sub]; ring
  scale b f := by rw [L.scale]; ring

theorem low (h : IsPrimitiveRoot ζ D) {m : ℕ} (hm : 0 < m) (hs : 3*m ≤ D) :
    (∀ j, j ≤ m → (mixture (grid ζ m D)).E (C ζ j) =
      (↑(first m j) : ℂ) / (↑(2*m) : ℂ)) ∧
    (∀ j, j ≤ m → (grid ζ (2*m) D).E (C ζ j) =
      (↑(second m j) : ℂ) / (↑(2*m) : ℂ)) := by
  constructor
  · intro j hj
    change (C ζ j 0 + (grid ζ m D).E (C ζ j))/2 = _
    rw [cosine h (by omega) (by omega : m+j ≤ D)]
    have ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    simp only [C, pow_zero,first, Nat.cast_add, Nat.cast_mul,Nat.cast_ofNat]
    field_simp
    ring
  · intro j hj
    exact cosine h (by omega) (by omega : 2*m+j ≤ D)

def node (ζ a : ℂ) (t : ℕ) := a + (1 - C ζ 1 t) / 4

theorem base (t : ℕ) : C ζ 0 t = 1 := by simp [C]

theorem sym (ζ : ℂ) (k t : ℕ) :
    C ζ k t = ((ζ ^ t)^k + ((ζ ^ t)^k)⁻¹)/2 := by
  rw [C,inv_pow,pow_right_comm ζ k t]

theorem shifts (hz : ζ ≠ 0) (a : ℂ) :
    Recurrence (C ζ) (node ζ a) (a+1/4) (1/8) := by
  intro j t
  unfold node
  cases j with
  | zero =>
    simp only [prev, base, Nat.zero_add]
    ring
  | succ j =>
    have h := pow_ne_zero t hz
    simp only [sym,prev,pow_succ,pow_zero,one_mul]
    field_simp
    ring

theorem lift_grid (h : IsPrimitiveRoot ζ D) {m : ℕ} (hm : 0 < m) (hs : 3*m ≤ D)
    (a : ℂ) (nz : ∀ t, node ζ a t ≠ 0) :
    Matches (tilt (mixture (grid ζ m D)) (node ζ a) a)
      (tilt (grid ζ (2*m) D) (node ζ a) a) (m+1) := by
  obtain ⟨h₀,h₁⟩ := low h hm hs
  apply tilt_matches _ _ (shifts (h.ne_zero (by omega)) a) nz base
  intro j hj
  rw [h₀ j hj, h₁ j hj, low_coefficients hj]

end Abilitesophi.Grid
