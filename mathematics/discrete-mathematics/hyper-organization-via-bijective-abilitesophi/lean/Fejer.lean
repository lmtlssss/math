import Grid
import Concentration
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination
noncomputable section
namespace Abilitesophi.Fejer
open Finset Abilitesophi.Grid Abilitesophi.Concentration
open scoped ComplexConjugate
variable {ζ : ℂ} {D m : ℕ}

theorem norm1 (h : IsPrimitiveRoot ζ D) (hd : 0 < D) : ‖ζ‖ = 1 := by
  have e : ‖ζ‖ ^ D = 1 ^ D := by rw [← norm_pow, h.pow_eq_one,norm_one,one_pow]
  exact (pow_left_inj₀ (norm_nonneg ζ) zero_le_one hd.ne').mp e

theorem conj_inv {z : ℂ} (h : ‖z‖ = 1) : conj z = z⁻¹ := by
  have hz : z ≠ 0 := norm_ne_zero_iff.mp (by rw [h]; norm_num)
  apply mul_left_cancel₀ hz
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,h,one_pow,Complex.ofReal_one,mul_inv_cancel₀ hz]

def cs (ζ : ℂ) (j t : ℕ) := ((ζ^t)^j).re
def w (ζ : ℂ) (m D t : ℕ) := ‖∑ u ∈ range m, (ζ^u)^t‖^2 / ((m:ℝ)*D)

theorem complex_cs (h : ‖ζ‖ = 1) (j t : ℕ) : (cs ζ j t : ℂ) = C ζ j t := by
  rw [cs, Grid.sym, ← conj_inv (z := (ζ^t)^j) (by simp [norm_pow,h])]
  rw [Complex.add_conj]
  push_cast
  ring

theorem expand (h : ‖ζ‖ = 1) (m t : ℕ) :
    (↑(‖∑ u ∈ range m, (ζ^u)^t‖^2) : ℂ) =
    ∑ u ∈ range m, ∑ v ∈ range m, (ζ^u / ζ^v)^t := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sum, Finset.sum_mul]
  apply sum_congr rfl
  intro u _
  rw [mul_sum]
  apply sum_congr rfl
  intro v _
  rw [map_pow,map_pow,conj_inv h,div_pow,div_eq_mul_inv,inv_pow,inv_pow]

theorem real_grid (h : ‖ζ‖ = 1) (m D : ℕ) (f : ℕ → ℝ) :
    (↑(∑ t ∈ range D, w ζ m D t * f t) : ℂ) =
      (grid ζ m D).E (fun t => ↑(f t)) := by
  change _ = A ζ m D _
  unfold w A
  simp only [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_natCast]
  simp_rw [expand h, div_mul_eq_mul_div, sum_mul]
  rw [← Finset.sum_div, sum_comm]
  congr 1
  exact sum_congr rfl fun _ _ => sum_comm

theorem w_sum (h : IsPrimitiveRoot ζ D) (hd : 0 < D) (hm : 0 < m) (hs : m ≤ D) :
    ∑ t ∈ range D, w ζ m D t = 1 := by
  have hh := real_grid (norm1 h hd) m D (fun _ => 1)
  have eq : (fun _ : ℕ => ((1:ℝ):ℂ)) = C ζ 0 := by funext t; simp [base]
  rw [eq, cosine h hd (by omega : m+0 ≤ D), Nat.sub_zero,div_self (Nat.cast_ne_zero.mpr hm.ne')] at hh
  apply Complex.ofReal_injective
  simpa only [mul_one,Complex.ofReal_one] using hh

def realLaw (h : IsPrimitiveRoot ζ D) (hd : 0 < D) (hm : 0 < m) (hs : m ≤ D) :
    Law ℕ where
  E f := ∑ t ∈ range D, w ζ m D t * f t
  add f g := by simp only [mul_add,sum_add_distrib]
  scale a f := by simp only [mul_left_comm _ a, ← mul_sum]
  const a := by rw [← sum_mul,w_sum h hd hm hs,one_mul]
  mono hf := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hf i) (by unfold w; positivity)

def mix (L : Law ℕ) : Law ℕ where
  E f := (f 0 + L.E f)/2
  add f g := by rw [L.add]; ring
  scale a f := by rw [L.scale]; ring
  const a := by rw [L.const]; ring
  mono hf := by linarith [hf 0, L.mono hf]


theorem freq (h : IsPrimitiveRoot ζ D) (hd : 0 < D) (hm : 0 < m)
    (hs : m ≤ D) {j : ℕ} (hk : m+j ≤ D) :
    (realLaw h hd hm hs).E (cs ζ j) = (↑(m-j) : ℝ) / m := by
  have eq := real_grid (norm1 h hd) m D (cs ζ j)
  simp_rw [complex_cs (norm1 h hd)] at eq
  rw [cosine h hd hk] at eq
  change (∑ t ∈ range D, w ζ m D t * cs ζ j t) = _
  apply Complex.ofReal_injective
  rw [Complex.ofReal_div,Complex.ofReal_natCast,Complex.ofReal_natCast]
  exact eq

def L (h : IsPrimitiveRoot ζ D) (hm : 0 < m) (hs : 4*m ≤ D) :=
  mix (realLaw h (by omega) hm (by omega))
def K (h : IsPrimitiveRoot ζ D) (hm : 0 < m) (hs : 4*m ≤ D) :=
  realLaw h (by omega) (by omega : 0 < 2*m) (by omega)

theorem low_band (h : IsPrimitiveRoot ζ D) (hm : 0 < m) (hs : 4*m ≤ D)
    {j : ℕ} (hj : j ≤ m) :
    (L h hm hs).E (cs ζ j) = (K h hm hs).E (cs ζ j) := by
  change (cs ζ j 0 + (realLaw h (by omega) hm (by omega)).E _)/2 = _
  unfold K
  rw [freq h _ hm _ (by omega : m+j ≤ D), freq h _ _ _ (by omega : 2*m+j ≤ D)]
  have eq : cs ζ j 0 = 1 := by simp [cs]
  rw [eq, Nat.cast_sub hj,Nat.cast_sub (by omega : j ≤ 2*m)]
  have mp : 0 < (m:ℝ) := by exact_mod_cast hm
  push_cast
  field_simp
  ring

theorem high_band (h : IsPrimitiveRoot ζ D) (hm : 0 < m) (hs : 4*m ≤ D)
    {j : ℕ} (hj : 2*m ≤ j) (hk : 2*m+j ≤ D) :
    (L h hm hs).E (cs ζ j) - (K h hm hs).E (cs ζ j) = 1/2 := by
  change (cs ζ j 0 + (realLaw h (by omega) hm (by omega)).E _)/2 - _ = _
  unfold K
  rw [freq h _ hm _ (by omega : m+j ≤ D), freq h _ _ _ hk]
  simp [cs, Nat.sub_eq_zero_of_le hj, Nat.sub_eq_zero_of_le (show m ≤ j by omega)]

theorem alias_freq (h : IsPrimitiveRoot ζ D) (hd : 0 < D) (k : ℕ) :
    ∃ j : ℕ, 2*j ≤ D ∧ cs ζ k = cs ζ j := by
  let r := k % D
  have e : ζ^r = ζ^k := by
    dsimp [r]
    rw [h.eq_orderOf, pow_mod_orderOf]
  by_cases small : 2*r ≤ D
  · refine ⟨r,small,?_⟩
    funext t
    rw [cs,cs,pow_right_comm ζ t r,e,pow_right_comm ζ t k]
  · have rd : r < D := Nat.mod_lt k hd
    refine ⟨D-r,by omega,?_⟩
    have f : ζ^(D-r) = conj (ζ^k) := by
      rw [← e, conj_inv (by simp [norm_pow,norm1 h hd])]
      have nz := pow_ne_zero r (h.ne_zero hd.ne')
      apply mul_right_cancel₀ nz
      rw [← pow_add,Nat.sub_add_cancel rd.le,h.pow_eq_one,inv_mul_cancel₀ nz]
    funext t
    rw [cs,cs,pow_right_comm ζ t (D-r),f,← map_pow,Complex.conj_re,pow_right_comm ζ t k]

theorem dominates (h : IsPrimitiveRoot ζ D) (hm : 0 < m) (hs : 4*m ≤ D)
    (k : ℕ) : (K h hm hs).E (cs ζ k) ≤ (L h hm hs).E (cs ζ k) := by
  obtain ⟨j, hj,e⟩ := alias_freq h (by omega) k
  rw [e]
  by_cases sm : j ≤ m
  · exact (low_band h hm hs sm).ge
  by_cases bg : 2*m ≤ j
  · linarith [high_band h hm hs bg (by omega)]
  change _ ≤ (cs ζ j 0 + (realLaw h (by omega) hm (by omega)).E _)/2
  unfold K
  rw [freq h _ hm _ (by omega : m+j ≤ D), freq h _ _ _ (by omega : 2*m+j ≤ D)]
  have eq : cs ζ j 0 = 1 := by simp [cs]
  rw [eq, Nat.sub_eq_zero_of_le (by omega : m ≤ j), Nat.cast_zero, zero_div,add_zero,
      Nat.cast_sub (by omega : j ≤ 2*m)]
  have le : (m:ℝ) ≤ j := by exact_mod_cast (show m ≤ j by omega)
  push_cast
  have mp : 0 < (m:ℝ) := by exact_mod_cast hm
  field_simp
  linarith


def z (ζ : ℂ) (a : ℝ) (t : ℕ) := a + (1 - cs ζ 1 t)/4

theorem z_span (h : ‖ζ‖ = 1) (a : ℝ) (t : ℕ) :
    a ≤ z ζ a t ∧ z ζ a t ≤ a + 1/2 := by
  have b := Complex.abs_re_le_norm ((ζ^t)^1)
  rw [norm_pow,norm_pow,h,one_pow,one_pow] at b
  unfold z cs
  exact ⟨by linarith [(abs_le.mp b).2], by linarith [(abs_le.mp b).1]⟩

theorem distance (h : ‖ζ‖ = 1) (a q : ℝ) (rel : (1-q)^2 = 8*q*a) (t : ℕ) :
    ‖1-(q:ℂ)*ζ^t‖^2 = 8*q*z ζ a t := by
  have u : ‖ζ ^ t‖ = 1 := by simp [norm_pow,h]
  have s : (ζ^t).re ^ 2 + (ζ^t).im ^ 2 = 1 := by
    rw [sq,sq,← Complex.normSq_apply,Complex.normSq_eq_norm_sq,u,one_pow]
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, z, cs,
    zero_mul,pow_one]
  linear_combination rel + q^2 * s

theorem log_series (h : ‖ζ‖ = 1) {a q : ℝ} (ha : 0 < a)
    (hq : 0 < q) (hu : q < 1) (rel : (1-q)^2 = 8*q*a) (t : ℕ) :
    HasSum (fun k : ℕ => (2*q^k/k) * cs ζ k t) (-Real.log (z ζ a t) - Real.log (8*q)) := by
  have hq' : ‖(q:ℂ) * ζ^t‖ < 1 := by
    rw [norm_mul,norm_pow,h,one_pow,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hq]
    exact hu
  have hh := (Complex.hasSum_re (Complex.hasSum_taylorSeries_neg_log hq')).mul_left (2:ℝ)
  rw [Complex.neg_re,Complex.log_re] at hh
  have e : -Real.log (z ζ a t) - Real.log (8*q) = 2 * -Real.log ‖1-(q:ℂ)*ζ^t‖ := by
    have l := congrArg Real.log (distance h a q rel t)
    rw [Real.log_pow,Real.log_mul (by positivity) (ha.trans_le (z_span h a t).1).ne'] at l
    norm_num at l
    linarith
  rw [e]
  convert hh using 1
  funext k
  rw [mul_pow, ← Complex.ofReal_pow, ← Complex.ofReal_natCast k, Complex.div_ofReal_re,
      Complex.re_ofReal_mul, cs]
  ring


open Real
theorem binary_as_log {x : ℝ} (hp : 0 < x) (hx : x < 1) :
    -log x + (1-x) ≤ binary x / x ∧ binary x / x ≤ -log x + 1 := by
  have t : 0 < 1-x := by linarith
  have u := Real.log_le_sub_one_of_pos t
  have v := Real.log_le_sub_one_of_pos (inv_pos.mpr t)
  rw [Real.log_inv] at v
  have w := mul_le_mul_of_nonneg_left v t.le
  rw [mul_sub,mul_inv_cancel₀ t.ne'] at w
  rw [le_div_iff₀ hp,div_le_iff₀ hp]
  unfold binary
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left u t.le]
  · nlinarith

theorem harmonic {A B : ℕ} (ha : 0 < A) (h : A ≤ B) :
    log B - log A ≤ ∑ j ∈ Ico A B, 1/(j:ℝ) := by
  have e : ∑ j ∈ Ico A B, (log (↑(j+1:ℕ)) - log (j:ℝ)) = log B - log A := by
    rw [sum_Ico_eq_sub _ h, sum_range_sub (fun j => log (j:ℝ)), sum_range_sub (fun j => log (j:ℝ))]
    ring
  rw [← e]
  apply sum_le_sum
  intro j hj
  have h0 := ha.trans_le (mem_Ico.mp hj).1
  have j0 : 0 < (j:ℝ) := by exact_mod_cast h0
  rw [← log_div (by positivity) j0.ne']
  apply le_trans (log_le_sub_one_of_pos (by positivity))
  rw [Nat.cast_add,Nat.cast_one,add_div,div_self j0.ne']
  linarith

theorem param {a : ℝ} (ha : 0 < a) :
    ∃ q : ℝ, 0 < q ∧ q < 1 ∧ (1-q)^2 = 8*q*a := by
  have s := Real.sq_sqrt (by positivity : (0:ℝ) ≤ 8*a+16*a^2)
  have u := Real.sqrt_nonneg (8*a + 16*a^2)
  refine ⟨1+4*a - Real.sqrt (8*a+16*a^2),?_,?_,?_⟩
  · nlinarith
  · nlinarith
  · nlinarith

theorem lower_power {a q : ℝ} (ha : 0 < a) (hq : 0 < q)
    (hu : q < 1) (rel : (1-q)^2 = 8*q*a) {k : ℕ}
    (bound : 512 * (k:ℝ)^2 * a ≤ 1) : (7:ℝ)/8 ≤ q^k := by
  have h : ((k:ℝ)*(1-q))^2 ≤ (1/8:ℝ)^2 := by
    rw [mul_pow, rel]
    nlinarith [mul_le_mul_of_nonneg_left hu.le (show 0 ≤ (k:ℝ)^2*a by positivity)]
  have p := one_add_mul_le_pow (show (-2:ℝ) ≤ q-1 by linarith) k
  rw [show 1+(q-1) = q by ring] at p
  nlinarith

theorem attenuation {n : ℕ} (hn : 2 ≤ n) :
    (1:ℝ)/2 ≤ 1 - (1-(n:ℝ)⁻¹)^(n-1) := by
  let k := n-1
  have hn' : 2 ≤ (n:ℝ) := by exact_mod_cast hn
  have t : (k:ℝ) = n-1 := by unfold k; rw [Nat.cast_sub (by omega),Nat.cast_one]
  have kp : 0 < (k:ℝ) := by linarith
  have eq : 1-(n:ℝ)⁻¹ = (1+(k:ℝ)⁻¹)⁻¹ := by
    rw [t]
    have n' : 0 < (n:ℝ) := by linarith
    have k' : 0 < (n:ℝ)-1 := by linarith
    field_simp
    ring
  have b := one_add_mul_le_pow (show (-2:ℝ) ≤ (k:ℝ)⁻¹ by linarith [inv_pos.mpr kp]) k
  rw [mul_inv_cancel₀ kp.ne'] at b
  rw [eq, inv_pow]
  have u := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1+1) b
  simp only [one_div] at u
  change (1:ℝ)/2 ≤ 1 - ((1+(k:ℝ)⁻¹)^k)⁻¹
  linarith




theorem finite_sum_series (f : ℕ → ℕ → ℝ) (g : ℕ → ℝ)
    (h : ∀ t, HasSum (fun k => f k t) (g t)) (w : ℕ → ℝ) (D : ℕ) :
    HasSum (fun k => ∑ t ∈ range D, w t * f k t) (∑ t ∈ range D, w t * g t) := by
  induction D with
  | zero =>
    simp only [range_zero,sum_empty]
    exact hasSum_zero
  | succ D ih =>
    simp only [sum_range_succ]
    exact ih.add ((h D).mul_left (w D))

theorem log_advantage (h : IsPrimitiveRoot ζ D) (hm : 0 < m) (hs : 4*m ≤ D)
    {a q : ℝ} (ha : 0 < a) (hq : 0 < q) (hu : q < 1) (rel : (1-q)^2 = 8*q*a) :
    HasSum (fun j : ℕ => (2*q^j/j) * ((L h hm hs).E (cs ζ j) - (K h hm hs).E (cs ζ j)))
      ((L h hm hs).E (fun t => -Real.log (z ζ a t)) -
       (K h hm hs).E (fun t => -Real.log (z ζ a t))) := by
  let f := fun (j t : ℕ) => (2*q^j/j) * cs ζ j t
  let g := fun t => -Real.log (z ζ a t) - Real.log (8*q)
  have s : ∀ t, HasSum (fun k => f k t) (g t) :=
    log_series (norm1 h (by omega)) ha hq hu rel
  have e : HasSum (fun j => (L h hm hs).E (f j)) ((L h hm hs).E g) := by
    simp only [L, mix,realLaw]
    exact ((s 0).add (finite_sum_series f g s (w ζ m D) D)).div_const 2
  have e' : HasSum (fun j => (K h hm hs).E (f j)) ((K h hm hs).E g) :=
    finite_sum_series f g s (w ζ (2*m) D) D
  have d := e.sub e'
  unfold g f at d
  simp only [sub_eq_add_neg, Law.add,Law.const,Law.scale] at d
  convert d using 1
  · funext j; ring
  · ring

def ceiling (m : ℕ) := (2*m) * 2^29

theorem strong (h : IsPrimitiveRoot ζ D) (hm : 0 < m) (hs : 4*m ≤ D)
    (size : 2*m + ceiling m ≤ D) {a : ℝ} (ha : 0 < a)
    (small : 512*(ceiling m : ℝ)^2 * a ≤ 1) :
    (12:ℝ) ≤ (L h hm hs).E (fun t => -Real.log (z ζ a t)) -
       (K h hm hs).E (fun t => -Real.log (z ζ a t)) := by
  obtain ⟨q,hq,hu,rel⟩ := param ha
  have H := log_advantage h hm hs ha hq hu rel
  have lb := H.summable.sum_le_tsum (Ico (2*m) (ceiling m))
    (fun k _ => mul_nonneg (by positivity) (sub_nonneg.mpr (dominates h hm hs k)))
  rw [H.tsum_eq] at lb
  refine le_trans ?_ lb
  have cn : 2*m ≤ ceiling m := by unfold ceiling; omega
  have b := harmonic (by omega : 0 < 2*m) cn
  have c : Real.log (ceiling m) - Real.log (↑(2*m:ℕ)) ≥ (29:ℝ)/2 := by
    have d : (1:ℝ)/2 ≤ Real.log 2 := by
      have e := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)
      linarith
    unfold ceiling
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Real.log_mul (by positivity) (by positivity),
      Real.log_pow]
    norm_num
    linarith
  have d := mul_le_mul_of_nonneg_left (c.trans b) (by norm_num : 0 ≤ (7:ℝ)/8)
  rw [mul_sum] at d
  refine (le_trans (by norm_num : (12:ℝ) ≤ 7/8 * (29/2)) d).trans ?_
  apply sum_le_sum
  intro k hk
  obtain ⟨km,ck⟩ := mem_Ico.mp hk
  rw [high_band h hm hs km (by omega)]
  have small' : 512 * (k:ℝ)^2 * a ≤ 1 := by
    refine le_trans ?_ small
    gcongr
  have p := lower_power ha hq hu rel small'
  have kp : 0 < (k:ℝ) := by exact_mod_cast (by omega : 0 < k)
  field_simp
  linarith

theorem separated (h : IsPrimitiveRoot ζ D) (hm : 0 < m) (hs : 4*m ≤ D)
    (size : 2*m + ceiling m ≤ D) {n : ℕ} (hn : 3 ≤ n)
    (small : 512*(ceiling m : ℝ)^2 * (n:ℝ)⁻¹ ≤ 1) :
    let Z := z ζ (n:ℝ)⁻¹
    let p := 1 - (1-(n:ℝ)⁻¹)^(n-1)
    5 < p*(L h hm hs).E (fun t => binary (Z t) / Z t) -
        p*(K h hm hs).E (fun t => binary (Z t) / Z t) := by
  intro Z p
  have np : 3 ≤ (n:ℝ) := by exact_mod_cast hn
  have an : 0 < (n:ℝ)⁻¹ := by positivity
  have b := strong h hm hs size an small
  have span (t : ℕ) : 0 < Z t ∧ Z t < 1 := by
    have d := z_span (norm1 h (by omega)) (n:ℝ)⁻¹ t
    have u := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 3) np
    simp only [one_div] at u
    exact ⟨an.trans_le d.1, d.2.trans_lt (by linarith)⟩
  have lo : (L h hm hs).E (fun t => - Real.log (Z t)) ≤
      (L h hm hs).E (fun t => binary (Z t) / Z t) := by
    apply Law.mono
    intro t
    have r := span t
    linarith [(binary_as_log r.1 r.2).1]
  have hi : (K h hm hs).E (fun t => binary (Z t) / Z t) ≤
      (K h hm hs).E (fun t => - Real.log (Z t) + 1) :=
    Law.mono _ fun t => (binary_as_log (span t).1 (span t).2).2
  rw [Law.add,Law.const] at hi
  have hp : 1/2 ≤ p := attenuation (by omega : 2 ≤ n)
  have diff : 11 ≤ (L h hm hs).E (fun t => binary (Z t) / Z t) -
        (K h hm hs).E (fun t => binary (Z t) / Z t) := by
    unfold Z at lo hi ⊢
    linarith
  rw [← mul_sub]
  exact lt_of_lt_of_le (by norm_num : (5:ℝ) < (1/2)*11)
    (mul_le_mul hp diff (by norm_num) (by linarith))

theorem z_mean (h : IsPrimitiveRoot ζ D) (hm : 0 < m) (hs : 4*m ≤ D) (a : ℝ) :
    (L h hm hs).E (z ζ a) = a + 1/(8*m) ∧
    (K h hm hs).E (z ζ a) = a + 1/(8*m) := by
  have e : z ζ a = (fun t => (a+1/4) + (-1/4) * cs ζ 1 t) := by
    funext t; unfold z; ring
  simp only [e, Law.add,Law.const,Law.scale,low_band h hm hs hm]
  have u : (K h hm hs).E (cs ζ 1) = (↑(2*m-1:ℕ):ℝ) / ↑(2*m:ℕ) := by
    unfold K
    exact freq h _ _ _ (by omega)
  have mp : 0 < (m:ℝ) := by exact_mod_cast hm
  rw [u,Nat.cast_sub (by omega : 1 ≤ 2*m)]
  apply and_self_iff.mpr
  push_cast
  field_simp
  ring

theorem finite_gap (h : IsPrimitiveRoot ζ D) (hm : 0 < m) (hs : 4*m ≤ D)
    (size : 2*m + ceiling m ≤ D) {n : ℕ} (hn : 3 ≤ n)
    (small : 512*(ceiling m : ℝ)^2 * (n:ℝ)⁻¹ ≤ 1)
    (budget : (↑(n-1:ℕ) : ℝ) * (1 + Real.log n)^2 *
      ((n:ℝ)⁻¹ * ((n:ℝ)⁻¹ + 1/(8*m))) ≤ 1/16) :
    let Z := z ζ (n:ℝ)⁻¹
    let pos : 0 < (n:ℝ)⁻¹ := by positivity
    let base : ∀ t, (n:ℝ)⁻¹ ≤ Z t := fun t => (z_span (norm1 h (by omega)) _ t).1
    ∃ mid : ℝ, ∀ (p q : List (ℕ × Bool) → ℝ),
      (∀ t : List (ℕ × Bool), t.length = n-1 → 0 ≤ p t) →
      (∀ t : List (ℕ × Bool), t.length = n-1 → q t ≤ 1) →
      (∀ t : List (ℕ × Bool), t.length = n-1 → mid + 1 < score Z t → 2/3 ≤ p t) →
      (∀ t : List (ℕ × Bool), t.length = n-1 → score Z t + 1 < mid → q t ≤ 1/3) →
      1/4 ≤ |(iid (thinning (L h hm hs) Z (n:ℝ)⁻¹ pos base) (n-1)).E p -
             (iid (thinning (K h hm hs) Z (n:ℝ)⁻¹ pos base) (n-1)).E q| := by
  intro Z pos base
  let mid := (1 - (1-(n:ℝ)⁻¹)^(n-1)) * (K h hm hs).E (fun t => binary (Z t) / Z t) + 2
  refine ⟨mid, ?_⟩
  intro p q hp hq hy hn'
  have np : 3 ≤ (n:ℝ) := by exact_mod_cast hn
  refine tilted_gap _ _ Z n (by linarith) pos base ?_ (n-1) p q mid ?_ le_rfl ?_ ?_ hp hq hy hn'
  · intro t
    have u := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 3) np
    simp only [one_div] at u
    exact (z_span (norm1 h (by omega)) _ t).2.trans_lt (by linarith)
  · unfold mid Z
    have b := separated h hm hs size hn small
    dsimp only at b
    linarith
  · unfold Z
    rw [(z_mean h hm hs _).1]
    exact budget
  · unfold Z
    rw [(z_mean h hm hs _).2]
    exact budget


/-- The finite real probability laws have precisely the complex Fourier averages
used in Grid, including the tilted low moments. -/
theorem compatible (h : IsPrimitiveRoot ζ D) (hm : 0 < m) (hs : 4*m ≤ D)
    (a : ℝ) (ha : 0 < a) :
    (∀ f : ℕ → ℝ, (↑((L h hm hs).E f) : ℂ) =
      (mixture (grid ζ m D)).E (fun t => ↑(f t))) ∧
    (∀ f : ℕ → ℝ, (↑((K h hm hs).E f) : ℂ) =
      (grid ζ (2*m) D).E (fun t => ↑(f t))) ∧
    (∀ t, (↑(z ζ a t) : ℂ) = node ζ (↑a) t) ∧
    Moment.Matches (Moment.tilt (mixture (grid ζ m D)) (node ζ a) a)
      (Moment.tilt (grid ζ (2*m) D) (node ζ a) a) (m+1) := by
  have norm := norm1 h (by omega)
  have coord (t : ℕ) : (↑(z ζ a t) : ℂ) = node ζ (↑a) t := by
    unfold z node
    push_cast
    rw [complex_cs norm]
  refine ⟨?_, real_grid norm (2*m) D, coord, Grid.lift_grid h hm (by omega) a ?_⟩
  · intro f
    change (↑((f 0 + ∑ t ∈ range D, w ζ m D t * f t)/2) : ℂ) =
      (↑(f 0) + (grid ζ m D).E (fun t => ↑(f t)))/2
    rw [Complex.ofReal_div, Complex.ofReal_add,real_grid norm]
    norm_num
  · intro t
    rw [← coord]
    exact_mod_cast (ha.trans_le (z_span norm a t).1).ne'

end Abilitesophi.Fejer
