import Cone
import FromLabels

noncomputable section
namespace Abilitesophi.Relative
open MeasureTheory Real Set
open scoped InnerProductSpace

variable {I H : Type} [Fintype I] [NormedAddCommGroup H] [InnerProductSpace ℂ H] {n : ℕ}

theorem radial_int (n t : ℝ) (hn : 0 ≤ n) (ht : 0 ≤ t) :
    IntegrableOn (Gram.radial n) (Ioc 0 t) := by
  have hi : IntervalIntegrable (fun r : ℝ => r^(-(1/2:ℝ))) volume 0 t :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have h := (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mp hi
  apply Integrable.congr (h.const_mul (√(4*n/3)))
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  have hp := hr.1
  symm
  rw [Gram.radial, show 4*n/(3*r) = 4*n/3/r by ring, Real.sqrt_div (by positivity),
    Real.rpow_neg hp.le,← Real.sqrt_eq_rpow,div_eq_mul_inv (√(4*n/3))]

theorem first_term (O : Family I (Reg n H)) (s : Reg n H) (hs : ‖s‖ = 1)
    (hn : 2 ≤ (n:ℝ)) (t : ℝ) (ht : 0 < t) :
    Has O (fun i l => 1 - (gaussian (column O s) t i l:ℂ))
      ((∫ r in (0:ℝ)..t, Gram.radial n r)+1) := by
  let x := column O s
  let f : ℝ → I → I → ℂ := fun r i l =>
    ↑((dist2 x i l/2)*exp ((-(dist2 x i l/2))*r))
  have hi := radial_int n t (by positivity) ht.le
  have aux (r : ℝ) (hr : r ∈ Ioc 0 t) : Has O (f r) (Gram.radial n r) := by
    have a := (setup O s hs hn r hr.1).scale (1/2) (by norm_num)
    rw [show (1:ℝ)/2*(2*Gram.radial n r) = Gram.radial n r by ring] at a
    convert a using 1
    funext i l
    simp only [f,Pi.smul_apply,gaussian,Complex.real_smul,x]
    rw [show -(dist2 (column O s) i l/2)*r = -(r/2)*dist2 (column O s) i l by ring]
    push_cast
    ring
  have h := integrate ht f (Gram.radial n) (by unfold f; fun_prop) hi aux (by norm_num : (0:ℝ)<1)
  convert h using 1
  funext i l
  simp only [f,intervalIntegral.integral_ofReal,Gram.gram_integral,Complex.ofReal_sub,
    Complex.ofReal_one,gaussian,x]
  rw [show -(dist2 (column O s) i l/2)*t = -(t/2)*dist2 (column O s) i l by ring]

def ph (a u : ℝ) := Complex.exp ((a:ℂ)*Complex.I*u)
theorem norm_ph (a u : ℝ) : ‖ph a u‖ = 1 := by
  rw [ph, mul_right_comm,← Complex.ofReal_mul,Complex.norm_exp_ofReal_mul_I]

theorem phase_product (a b u : ℝ) :
    starRingEnd ℂ (ph a u) * ph b u = ph (b-a) u := by
  unfold ph
  rw [← Complex.exp_conj, ← Complex.exp_add]
  simp only [map_mul,Complex.conj_ofReal,Complex.conj_I,Complex.ofReal_sub]
  congr 1
  ring

def rate (n : ℕ) (t : ℝ) := 2 * √(2*(1+log n)^2 + 8 + n/t)

theorem middle_term (O : Family I (Reg n H)) (s : Reg n H) (hs : ‖s‖ = 1)
    (hn : 2 ≤ (n:ℝ)) (t : ℝ) (ht : 0 < t) (u : ℝ) (hu : 0 ≤ u) (hut : u ≤ t) :
    let x := column O s
    Has O (fun i l => (gaussian x t i l:ℂ) * (1 - ph (S x l - S x i) u)) (t*rate n t+1) := by
  intro x
  have hrate : 0 ≤ rate n t := by unfold rate; positivity
  rcases hu.eq_or_lt with hzero | hpos
  · subst u
    have h : Has O 0 (t*rate n t+1) := (zero O).mono (by positivity)
    simp only [ph,Complex.ofReal_zero,mul_zero,Complex.exp_zero,sub_self]
    simpa only [mul_zero] using (show Has O (fun _ _ => 0) _ from h)
  let f := fun (r : ℝ) (i l : I) =>
    (gaussian x t i l : ℂ) * (-((↑(S x l - S x i):ℂ) * Complex.I) *
      ph (S x l - S x i) r)
  have a (r : ℝ) (_ : r ∈ Ioc 0 u) : Has O (f r) (rate n t) := by
    have b := (entropy O s hs hn t ht).phases (fun i => ph (S x i) r)
      (fun l => ph (S x l) r * (-Complex.I)) (fun _ => norm_ph _ _)
      (by intro l; rw [norm_mul,norm_ph,norm_neg,Complex.norm_I,one_mul])
    convert b using 1
    funext i l
    unfold f
    rw [← mul_assoc (starRingEnd ℂ (ph (S x i) r)) _ (-Complex.I),phase_product,Complex.ofReal_mul]
    change _ = ph (S x l - S x i) r * (-Complex.I) *
      (↑(gaussian x t i l) * ↑(S x l - S x i))
    ring
    rfl
  have hi : IntegrableOn (fun _ : ℝ => rate n t) (Ioc 0 u) :=
    (continuous_const.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have h := integrate hpos f _ (by unfold f ph; fun_prop) hi a (by norm_num : (0:ℝ)<1)
  rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul] at h
  apply Has.mono _ (show u*rate n t+1 ≤ t*rate n t+1 from
    add_le_add_left (mul_le_mul_of_nonneg_right hut hrate) _)
  convert h using 1
  funext i l
  unfold f ph
  rw [intervalIntegral.integral_const_mul,Gram.phase_integral]

theorem per_phase (O : Family I (Reg n H)) (s : Reg n H) (hs : ‖s‖ = 1)
    (hn : 2 ≤ (n:ℝ)) (t : ℝ) (ht : 0 < t) (u : ℝ) (hu : 0 ≤ u) (hut : u ≤ t) :
    let x := column O s
    Has O (fun i l => 1 - ph (S x l - S x i) u)
      (18 * √(n*t) + 16*t*log n + 3) := by
  intro x
  have f := first_term O s hs hn t ht
  have m := middle_term O s hs hn t ht u hu hut
  have z := f.phases (fun i => ph (S x i) u) (fun i => ph (S x i) u)
       (fun _ => norm_ph _ _) (fun _ => norm_ph _ _)
  have a := (f.add m).add z.neg
  have cost := Gram.upper_envelope n t (√(2*(1+log n)^2 + 8)) hn ht
      (le_of_eq (Real.sq_sqrt (by positivity)))
  rw [Real.sq_sqrt (by positivity : (0:ℝ) ≤ 2*(1+log n)^2 + 8)] at cost
  have hpos : 0 ≤ (∫ r in (0:ℝ)..t, Gram.radial n r) := by
    rw [Gram.prepare n t (by positivity) ht.le]
    positivity
  refine Has.mono ?_ (B := 18 * √(n*t) + 16*t*log n + 3)
    (D := ((∫ r in (0:ℝ)..t, Gram.radial n r)+1) + (t*rate n t+1) +
      ((∫ r in (0:ℝ)..t, Gram.radial n r)+1)) (by unfold rate; linarith)
  convert a using 1
  funext i l
  simp only [Pi.add_apply, Pi.neg_apply,phase_product,x]
  ring

end Abilitesophi.Relative
