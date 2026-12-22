import FejerSign
import Mathlib.Data.Int.ModEq
import Mathlib.RingTheory.RootsOfUnity.Complex

/-! The sampled Fejér coefficients at every integer frequency, including
negative indices, the Nyquist frequency and all aliases. -/
noncomputable section
namespace Abilitesophi.Frequencies
open Finset Real Fejer
open scoped ComplexConjugate
variable {D j : ℕ} {ζ : ℂ}

def folded (D k : ℕ) := min (k % D) (D - k % D)
def distance (D : ℕ) (k : ℤ) := folded D k.natAbs

theorem nearest_nat (hd : 0 < D) (k : ℕ) :
    (∃ q : ℤ, |(k:ℤ) - D*q| = (folded D k:ℤ)) ∧
    ∀ q : ℤ, (folded D k:ℤ) ≤ |(k:ℤ) - D*q| := by
  let a : ℤ := ↑(k / D : ℕ)
  let r : ℤ := ↑(k % D)
  have h : (k:ℤ) = r + D*a := by
    unfold a r
    exact_mod_cast (Nat.mod_add_div k D).symm
  have hr : 0 ≤ r := by unfold r; positivity
  have hl : r < D := by unfold r; exact_mod_cast Nat.mod_lt k hd
  have f : (folded D k:ℤ) = min r (D-r) := by
    unfold folded r
    rw [Nat.cast_min,Nat.cast_sub (Nat.mod_lt k hd).le]
  have he : (k:ℤ) - D*a = r := by linarith
  have he' : (k:ℤ) - D*(a+1) = -(D-r) := by linarith
  rw [f]
  constructor
  · rcases le_total r (D-r) with u|u
    · exact ⟨a,by rw [he,abs_of_nonneg hr,min_eq_left u]⟩
    · exact ⟨a+1,by rw [he',abs_neg,abs_of_pos (by omega),min_eq_right u]⟩
  · intro q
    rcases le_or_gt q a with u|u
    · have g := mul_le_mul_of_nonneg_left u (Int.natCast_nonneg D)
      exact (min_le_left _ _).trans ((show r ≤ (k:ℤ)-D*q by linarith).trans (le_abs_self _))
    · have g := mul_le_mul_of_nonneg_left (show a+1 ≤ q by omega) (Int.natCast_nonneg D)
      exact (min_le_right _ _).trans
        ((show (D:ℤ)-r ≤ -((k:ℤ)-D*q) by linarith).trans (neg_le_abs _))

theorem nearest (hd : 0 < D) (k : ℤ) :
    (∃ q : ℤ, |k - D*q| = (distance D k:ℤ)) ∧
    ∀ q : ℤ, (distance D k:ℤ) ≤ |k - D*q| := by
  unfold distance
  obtain ⟨⟨a,ha⟩,h⟩ := nearest_nat hd k.natAbs
  rcases le_or_gt 0 k with p|p
  · rw [Int.natCast_natAbs,abs_of_nonneg p] at h ha
    exact ⟨⟨a,ha⟩,h⟩
  · rw [Int.natCast_natAbs,abs_of_neg p] at h ha
    constructor
    · exact ⟨-a,by rw [show k - D*(-a) = -(-k-D*a) by ring,abs_neg,ha]⟩
    · intro q
      rw [show k - D*q = -(-k-D*(-q)) by ring,abs_neg]
      exact h _

theorem fold_alias (h : IsPrimitiveRoot ζ D) (hd : 0 < D) (k : ℕ) :
    2 * folded D k ≤ D ∧ cs ζ k = cs ζ (folded D k) := by
  let r := k % D
  have rd : r < D := Nat.mod_lt k hd
  have e : ζ^r = ζ^k := by
    dsimp [r]
    rw [h.eq_orderOf,pow_mod_orderOf]
  change 2 * min r (D-r) ≤ D ∧ cs ζ k = cs ζ (min r (D-r))
  refine ⟨by omega,?_⟩
  rcases le_total r (D-r) with u|u
  · rw [min_eq_left u]
    funext t
    rw [cs,cs,pow_right_comm ζ t r,e,pow_right_comm ζ t k]
  · rw [min_eq_right u]
    have f : ζ^(D-r) = conj (ζ^k) := by
      rw [← e, conj_inv (by simp [norm_pow,norm1 h hd])]
      have nz := pow_ne_zero r (h.ne_zero hd.ne')
      apply mul_right_cancel₀ nz
      rw [← pow_add,Nat.sub_add_cancel rd.le,h.pow_eq_one,inv_mul_cancel₀ nz]
    funext t
    rw [cs,cs,pow_right_comm ζ t (D-r),f,← map_pow,Complex.conj_re,pow_right_comm ζ t k]

theorem moment (h : IsPrimitiveRoot ζ D) (hd : 0 < D) (hj : 0 < j)
    (hs : 2*j ≤ D) (k : ℕ) :
    (realLaw h hd hj (by omega)).E (cs ζ k) =
      max (1 - (folded D k:ℝ) / j) 0 := by
  obtain ⟨small,e⟩ := fold_alias h hd k
  rw [e,freq h hd hj _ (by omega : j+folded D k ≤ D)]
  have jp : 0 < (j:ℝ) := by exact_mod_cast hj
  rcases le_total (folded D k) j with u|u
  · have le : (folded D k:ℝ)/j ≤ 1 := (div_le_one jp).mpr (by exact_mod_cast u)
    rw [max_eq_left (sub_nonneg.mpr le),Nat.cast_sub u,sub_div,div_self jp.ne']
  · have le : 1 ≤ (folded D k:ℝ)/j := (one_le_div jp).mpr (by exact_mod_cast u)
    rw [max_eq_right (sub_nonpos.mpr le),Nat.sub_eq_zero_of_le u,Nat.cast_zero,zero_div]

def root (D : ℕ) := Complex.exp (2 * π * Complex.I / D)
def angle (D t : ℕ) : ℝ := 2 * π * t / D

theorem root_pow (D t j : ℕ) :
    ((root D)^t)^j = Complex.exp ((↑((j:ℝ) * angle D t):ℂ) * Complex.I) := by
  unfold angle root
  rw [← Complex.exp_nat_mul,← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem real_cosine (D : ℕ) (k : ℤ) :
    (fun t => cos ((k:ℝ)*angle D t)) = cs (root D) k.natAbs := by
  funext t
  rw [cs,root_pow,Complex.exp_ofReal_mul_I_re]
  have he : (k.natAbs:ℝ) = |(k:ℝ)| := by
    rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]
  rw [he]
  rcases le_or_gt 0 (k:ℝ) with h|h
  · rw [abs_of_nonneg h]
  · rw [abs_of_neg h,neg_mul,cos_neg]

def density (j D t : ℕ) : ℝ :=
  ‖∑ i ∈ range j, Complex.exp ((↑((i:ℝ) * angle D t):ℂ) * Complex.I)‖^2 / j

theorem exact_weight (j D t : ℕ) :
    w (root D) j D t = density j D t / D := by
  have eq (i : ℕ) : (root D ^ i)^t =
      Complex.exp ((↑((i:ℝ) * angle D t):ℂ) * Complex.I) := by
    rw [pow_right_comm,root_pow]
  unfold w density
  simp_rw [eq]
  ring

theorem density_total (hd : 0 < D) (hj : 0 < j) (hs : j ≤ D) :
    ∑ t ∈ range D, density j D t / D = 1 := by
  simp_rw [← exact_weight]
  exact w_sum (Complex.isPrimitiveRoot_exp D hd.ne') hd hj hs

theorem all_integers (hd : 0 < D) (hj : 0 < j) (hs : 2*j ≤ D) (k : ℤ) :
    (∑ t ∈ range D, density j D t / D * cos ((k:ℝ)*angle D t)) =
      max (1 - (distance D k:ℝ)/j) 0 := by
  have hh : IsPrimitiveRoot (root D) D := Complex.isPrimitiveRoot_exp D hd.ne'
  have he (t) : cos ((k:ℝ)*angle D t) = cs (root D) k.natAbs t :=
    congrFun (real_cosine D k) t
  simp_rw [← exact_weight,he]
  exact moment hh hd hj hs k.natAbs

theorem both_kernels {n : ℕ} (hn : 2^224 ≤ n) (k : ℤ) :
    let D := 8*n
    let m := depth n
    (∃ q : ℤ, |k - D*q| = (distance D k:ℤ)) ∧
    (∀ q : ℤ, (distance D k:ℤ) ≤ |k - D*q|) ∧
    ∀ j : ℕ, (j = m ∨ j = 2*m) →
      (∑ t ∈ range D, density j D t / D = 1) ∧
      (∑ t ∈ range D, density j D t / D * cos ((k:ℝ)*angle D t)) =
        max (1 - (distance D k:ℝ)/j) 0 := by
  intro D m
  obtain ⟨hm,hs,_,_⟩ := parameters hn
  change 0 < m at hm
  change 4*m ≤ D at hs
  have hd : 0 < D := by omega
  refine ⟨(nearest hd k).1,(nearest hd k).2,?_⟩
  intro j hj
  exact ⟨density_total hd (by omega) (by omega),all_integers hd (by omega) (by omega) k⟩

/-- Count ordered pairs of exponents in the expanded Fejér square. -/
def pairs (j D : ℕ) (k : ℤ) : ℕ :=
  ∑ u ∈ range j, ∑ v ∈ range j, if (u:ℤ)+k ≡ v [ZMOD (D:ℤ)] then 1 else 0

theorem pair_sym (j D : ℕ) (k : ℤ) : pairs j D (-k) = pairs j D k := by
  unfold pairs
  rw [sum_comm]
  refine sum_congr rfl fun v _ => sum_congr rfl fun u _ => ?_
  have e : (u:ℤ)+ -k ≡ v [ZMOD (D:ℤ)] ↔ (v:ℤ)+k ≡ u [ZMOD (D:ℤ)] := by
    rw [Int.modEq_iff_dvd,Int.modEq_iff_dvd,
      show (v:ℤ) - (u + -k) = -(u - (v + k)) by ring,Int.dvd_neg]
  simp only [e]

theorem triangular (j k : ℕ) :
    (∑ u ∈ range j, ∑ v ∈ range j, if u+k = v then (1:ℕ) else 0) = j-k := by
  simp only [sum_ite_eq,mem_range]
  have h (u : ℕ) : u+k < j ↔ u < j-k := by omega
  simp_rw [h,← sum_filter]
  have e : (range j).filter (fun i => i < j-k) = range (j-k) := by
    ext i
    simp only [mem_filter,mem_range]
    omega
  rw [e]
  simp

theorem pair_nat (hd : 0 < D) (hs : 2*j ≤ D) (k : ℕ) :
    pairs j D k = j - folded D k := by
  let r := k % D
  have hr : r < D := Nat.mod_lt k hd
  have step (u v : ℕ) (hv : v < j) :
      (u:ℤ) + (k:ℤ) ≡ v [ZMOD (D:ℤ)] ↔ (u+r)%D = v := by
    rw [← Nat.cast_add,Int.natCast_modEq_iff,Nat.ModEq,Nat.mod_eq_of_lt (by omega : v < D)]
    unfold r
    rw [Nat.add_mod_mod]
  change pairs j D k = j - min r (D-r)
  rcases le_total r (D-r) with a|a
  · rw [min_eq_left a,← triangular]
    unfold pairs
    refine sum_congr rfl fun u hu => sum_congr rfl fun v hv => ?_
    rw [mem_range] at hu hv
    simp only [step u v hv,Nat.mod_eq_of_lt (by omega : u+r < D)]
  · rw [min_eq_right a,← triangular]
    unfold pairs
    rw [sum_comm]
    refine sum_congr rfl fun v hv => sum_congr rfl fun u hu => ?_
    rw [mem_range] at hu hv
    have iff' : (u+r)%D = v ↔ v+(D-r) = u := by
      by_cases b : u+r < D
      · rw [Nat.mod_eq_of_lt b]; omega
      · rw [Nat.mod_eq_sub_mod (by omega : D ≤ u+r),
          Nat.mod_eq_of_lt (by omega : u+r-D < D)]
        omega
    simp only [step u v hv,iff']

theorem pair_count (hd : 0 < D) (hs : 2*j ≤ D) (k : ℤ) :
    pairs j D k = j - distance D k := by
  unfold distance
  have h := pair_nat hd hs k.natAbs
  rw [Int.natCast_natAbs] at h
  rcases le_or_gt 0 k with p|p
  · rwa [abs_of_nonneg p] at h
  · rwa [abs_of_neg p,pair_sym] at h

theorem all_bands {n : ℕ} (hn : 2^224 ≤ n) (k : ℤ) :
    let m := depth n
    let h : IsPrimitiveRoot (root (8*n)) (8*n) := Complex.isPrimitiveRoot_exp _ (by omega)
    let hm := (parameters hn).1
    let hs := (parameters hn).2.1
    let c := fun t => cos ((k:ℝ) * angle (8*n) t)
    let d := (L h hm hs).E c - (K h hm hs).E c
    0 ≤ d ∧ (k.natAbs ≤ m → d = 0) ∧
      (2*m ≤ k.natAbs → k.natAbs < 2^30*m → d = 1/2) := by
  intro m h hm hs c d
  unfold d c
  rw [real_cosine]
  refine ⟨sub_nonneg.mpr (dominates h hm hs k.natAbs),?_,?_⟩
  · intro u
    exact sub_eq_zero.mpr (low_band h hm hs u)
  · intro lo hi
    have hsize := (parameters hn).2.2.1
    change 2*m + ceiling m ≤ 8*n at hsize
    unfold ceiling at hsize
    exact high_band h hm hs lo (by omega)

open Concentration (thinning split)

theorem tilted_power (A : Concentration.Law ℕ) (z : ℕ → ℝ) (a : ℝ)
    (ha : 0 < a) (hz : ∀ t, a ≤ z t) (k : ℕ) :
    (thinning A z a ha hz).E (fun x => split z x ^ (k+1)) =
      a * A.E (fun t => z t ^ k) := by
  refine (Concentration.thin_eval A z a ha hz (fun x => x^(k+1)) (by simp)).trans ?_
  apply congrArg (fun y => a * y)
  apply congrArg A.E
  funext t
  rw [pow_succ,mul_div_cancel_right₀ _ (ha.trans_le (hz t)).ne']

theorem two_moments {m : ℕ} (h : IsPrimitiveRoot ζ D) (hm : 0 < m)
    (hs : 4*m ≤ D) {a : ℝ} (ha : 0 < a) :
    let Z := z ζ a
    let hz : ∀ t, a ≤ Z t := fun t => (z_span (norm1 h (by omega)) a t).1
    ∀ A : Concentration.Law ℕ, (A = L h hm hs ∨ A = K h hm hs) →
      (thinning A Z a ha hz).E (split Z) = a ∧
      (thinning A Z a ha hz).E (fun x => split Z x ^ 2) = a*(a + 1/(8*m)) := by
  intro Z hz A hA
  refine ⟨Concentration.thin_first A Z a ha hz,?_⟩
  rw [Concentration.thin_second]
  apply congrArg (fun y => a * y)
  rcases hA with rfl|rfl
  · exact (z_mean h hm hs a).1
  · exact (z_mean h hm hs a).2

theorem alias_orth (h : IsPrimitiveRoot ζ D) (hd : 0 < D) (a b : ℕ) :
    (∑ t ∈ range D, (ζ^a / ζ^b)^t) =
      if (a:ℤ) ≡ b [ZMOD (D:ℤ)] then (D:ℂ) else 0 := by
  have r (k : ℕ) : ζ^(k % D) = ζ^k := by rw [h.eq_orderOf,pow_mod_orderOf]
  have e := Grid.orth h hd (Nat.mod_lt a hd) (Nat.mod_lt b hd)
  rw [r a,r b] at e
  simpa only [Int.natCast_modEq_iff,Nat.ModEq] using e

theorem real_agreement {m : ℕ} (h : IsPrimitiveRoot ζ D) (hm : 0 < m)
    (hs : 4*m ≤ D) {a : ℝ} (ha : 0 < a) :
    let Z := z ζ a
    let hz : ∀ t, a ≤ Z t := fun t => (z_span (norm1 h (by omega)) a t).1
    let P := thinning (L h hm hs) Z a ha hz
    let Q := thinning (K h hm hs) Z a ha hz
    (∀ i : ℕ, i ≤ m+1 →
      P.E (fun t => split Z t ^ i) = Q.E (fun t => split Z t ^ i)) ∧
    ∀ (e : List ℕ) (r : ℕ), e.sum+r ≤ m+1 →
      let f := fun t => (Moment.monomial e r (Moment.stick 1 (FejerSign.coords Z t))).re
      (Concentration.iid P e.length).E f = (Concentration.iid Q e.length).E f := by
  intro Z hz P Q
  obtain ⟨la,lb,coord,mm⟩ := compatible h hm hs a ha
  have eq : (fun t => (↑(Z t):ℂ)) = Grid.node ζ (↑a) := funext coord
  rw [← eq] at mm
  constructor
  · intro i hi
    have v := congrArg Complex.re (mm i hi)
    rw [FejerSign.thin_real la ha hz,FejerSign.thin_real lb ha hz] at v
    simpa only [← Complex.ofReal_pow,Complex.ofReal_re] using v
  · intro e r hr f
    have v := congrArg Complex.re (Moment.stick_matches mm e r 1 hr)
    rw [FejerSign.real_iid la ha hz,FejerSign.real_iid lb ha hz] at v
    exact v

end Abilitesophi.Frequencies
