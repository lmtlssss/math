import Repeat
import Labels
import Gram

noncomputable section
namespace Abilitesophi.Relative
open Real Finset
open scoped InnerProductSpace
variable {I Q : Type} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q]

abbrev Family (I Q : Type) [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] :=
  I → Q ≃ₗᵢ[ℂ] Q

def entry (O : Family I Q) (i l : I) (u v : Q) :=
  ⟪u, O i v - O l v⟫_ℂ

def Has (O : Family I Q) (R : I → I → ℂ) (D : ℝ) : Prop :=
  ∃ (K : Type) (_ : Fintype K) (u v : I → K → Q),
    (∀ i l, (∑ k, entry O i l (u i k) (v l k)) = R i l) ∧
    (∀ i, (∑ k, (‖u i k‖^2 + ‖v i k‖^2)) ≤ 2*D)

variable {O : Family I Q} {R S : I → I → ℂ} {D B : ℝ}

theorem zero (O : Family I Q) : Has O 0 0 := by
  refine ⟨Empty,inferInstance,fun _ _ => 0,fun _ _ => 0,?_,?_⟩ <;> simp

theorem Has.mono (h : Has O R D) (hd : D ≤ B) : Has O R B := by
  obtain ⟨K,_,u,v,e,b⟩ := h
  exact ⟨K,‹Fintype K›,u,v,e,fun i => (b i).trans (mul_le_mul_of_nonneg_left hd (by norm_num : (0:ℝ) ≤ 2))⟩

theorem Has.add (h : Has O R D) (g : Has O S B) : Has O (R+S) (D+B) := by
  obtain ⟨K,_,u,v,e,b⟩ := h
  obtain ⟨L,_,u',v',e',b'⟩ := g
  refine ⟨K ⊕ L,inferInstance,fun i => Sum.elim (u i) (u' i),
    fun i => Sum.elim (v i) (v' i),?_,?_⟩
  · intro i l
    simp [Fintype.sum_sum_type,e,e']
  · intro i
    simp only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr]
    linarith [b i, b' i]

theorem mult (O : Family I Q) (i l : I) (u v : Q) (a b : ℂ) :
    entry O i l (a • u) (b • v) = (starRingEnd ℂ a * b) * entry O i l u v := by
  rw [entry,entry,map_smul,map_smul,← smul_sub,inner_smul_left,inner_smul_right,mul_assoc]

theorem Has.scale (h : Has O R D) (a : ℝ) (ha : 0 ≤ a) :
    Has O (a • R) (a*D) := by
  obtain ⟨K,_,u,v,e,b⟩ := h
  refine ⟨K,‹Fintype K›,fun i k => (↑(√a):ℂ) • u i k,fun i k => (↑(√a):ℂ) • v i k,?_,?_⟩
  · intro i l
    simp only [mult, Complex.conj_ofReal, ← mul_sum, e, ← sq, ← Complex.ofReal_pow, Real.sq_sqrt ha, Pi.smul_apply,Complex.real_smul]
  · intro i
    simp only [norm_smul,Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _),
      mul_pow,Real.sq_sqrt ha,← mul_add,← mul_sum]
    exact (mul_le_mul_of_nonneg_left (b i) ha).trans_eq (by ring)

theorem Has.phases (h : Has O R D) (a b : I → ℂ) (ha : ∀ i, ‖a i‖ = 1)
    (hb : ∀ i, ‖b i‖ = 1) :
    Has O (fun i l => (starRingEnd ℂ (a i) * b l) * R i l) D := by
  obtain ⟨K,_,u,v,e,budget⟩ := h
  refine ⟨K,‹Fintype K›,fun i k => a i • u i k,fun i k => b i • v i k,?_,?_⟩
  · intro i l
    simp only [mult,← mul_sum,e]
  · intro i
    simpa only [norm_smul,ha,hb,one_mul] using budget i

theorem Has.neg (h : Has O R D) : Has O (-R) D := by
  change Has O (fun i l => -R i l) D
  simpa using h.phases (fun _ => 1) (fun _ => -1) (by simp) (by simp)

theorem Has.swap (h : Has O R D) :
    Has O (fun i l => starRingEnd ℂ (R l i)) D := by
  obtain ⟨K,_,u,v,e,budget⟩ := h
  refine ⟨K,‹Fintype K›,fun i k => O i (v i k),fun l k => (O l).symm (u l k),?_,?_⟩
  · intro i l
    dsimp only
    rw [← e,map_sum]
    refine sum_congr rfl fun k _ => ?_
    simp only [entry,inner_sub_right,map_sub,inner_conj_symm,
      LinearIsometryEquiv.apply_symm_apply,LinearIsometryEquiv.inner_map_map]
    rw [← (O l).inner_map_map (v i k) ((O l).symm (u l k)),
      LinearIsometryEquiv.apply_symm_apply]
  · intro i
    simp only [LinearIsometryEquiv.norm_map]
    simpa only [add_comm] using budget i

abbrev ArraySpace (K Q : Type) [Fintype K] [NormedAddCommGroup Q] := PiLp 2 (fun _ : K => Q)

def lifted (O : Family I Q) (K : Type) [Fintype K] : Family I (ArraySpace K Q) :=
  fun i => LinearIsometryEquiv.piLpCongrRight 2 (fun _ => O i)

theorem Has.realize {T : Type} [NormedAddCommGroup T] [InnerProductSpace ℂ T]
    [FiniteDimensional ℂ Q] [FiniteDimensional ℂ T] [Fintype I]
    (h : Has O R D) (hd : 0 ≤ D) (s t : I → T) (hs : ∀ i, ‖s i‖ = 1)
    (e : ∀ i l, ⟪s i,s l⟫_ℂ - ⟪t i,t l⟫_ℂ = R i l) :
    ∃ (K : Type) (_ : Fintype K)
      (U : Conversion.Joint T (ArraySpace K Q) ≃ₗᵢ[ℂ] Conversion.Joint T (ArraySpace K Q))
      (m : ℕ), 0 < m ∧ (m:ℝ) < 5000 * D + 2 ∧
      ∀ i,
        let y := Conversion.normalized (Conversion.bank m (Conversion.out U (lifted O K i) (s i)) (Conversion.aux U (lifted O K i) (s i) m))
        ‖y‖ = 1 ∧ ‖y - Conversion.normalized (Conversion.bank m (fun _ => t i) (0 : Conversion.Pair (ArraySpace K Q)))‖ ≤ 3 / 100 := by
  obtain ⟨K,_,u,v,w,b⟩ := h
  refine ⟨K,‹Fintype K›,?_⟩
  apply Conversion.convert_bounded s t (lifted O K) (fun i => WithLp.toLp 2 (u i))
    (fun i => WithLp.toLp 2 (v i)) D hd hs
  · intro i l
    rw [e,← w,PiLp.inner_apply]
    rfl
  · intro i
    rw [PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2,← sum_add_distrib]
    exact (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr ((b i).trans_eq (by ring))

theorem balance {K : Type} [Fintype K] (u v : I → K → Q) (O : Family I Q) (d : ℝ)
    (hd : 0 < d) (hu : ∀ i, ∑ k, ‖u i k‖^2 ≤ d^2)
    (hv : ∀ i, ∑ k, ‖v i k‖^2 ≤ 1) :
    Has O (fun i l => ∑ k, entry O i l (u i k) (v l k)) d := by
  have h := Real.sqrt_pos.mpr hd
  refine ⟨K,‹Fintype K›,fun i k => ((↑(√d):ℂ)⁻¹) • u i k,
    fun i k => (↑(√d):ℂ) • v i k,?_,?_⟩
  · intro i l
    have ne : (↑(√d):ℂ) ≠ 0 := by exact_mod_cast h.ne'
    simp only [mult,map_inv₀,Complex.conj_ofReal,inv_mul_cancel₀ ne,one_mul]
  · intro i
    simp only [sum_add_distrib,norm_smul,norm_inv,Complex.norm_real,
      Real.norm_of_nonneg h.le,mul_pow,inv_pow,Real.sq_sqrt hd.le,← mul_sum]
    have t := add_le_add (mul_le_mul_of_nonneg_left (hu i) (inv_nonneg.mpr hd.le))
      (mul_le_mul_of_nonneg_left (hv i) hd.le)
    apply t.trans_eq
    rw [sq,inv_mul_cancel_left₀ hd.ne']
    ring

end Abilitesophi.Relative
