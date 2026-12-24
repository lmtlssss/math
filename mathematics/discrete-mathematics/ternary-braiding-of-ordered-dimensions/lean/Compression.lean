import LoadBlock
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-! A complete graph in arbitrary orthonormal coordinates. The mark is w.
Orthogonality of the exterior columns implies both the coupling norm
bound and the exact diagonal compression of the entrance loads. -/
noncomputable section
open Real Submodule Finset InnerProductSpace
open scoped InnerProductSpace
namespace Thread.Load.Geometry
open TwoLevel
set_option linter.unusedSectionVars false
variable {n : ℕ} {E K : Type}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (e : OrthonormalBasis (Fin n) ℂ E) (w : Fin n) (V : E →L[ℂ] K)

def u : E := ((√((n:ℝ)-1) : ℂ))⁻¹ • ∑ i ∈ univ.erase w, e i
def F := (ℂ ∙ u e w) ⊔ (ℂ ∙ e w)
instance : FiniteDimensional ℂ (F e w) := by unfold F; infer_instance
def total := ∑ i, e i
def A : E →L[ℂ] E := rankOne ℂ (total e) (total e) - 1 +
  (n:ℂ) • rankOne ℂ (e w) (e w)
def mu := (∑ i ∈ univ.erase w, ‖V (e i)‖^2) / ((n:ℝ)-1)

theorem hu : u e w ∈ F e w :=
  (le_sup_left : (ℂ ∙ u e w) ≤ F e w) (mem_span_singleton_self _)
theorem hw : e w ∈ F e w :=
  (le_sup_right : (ℂ ∙ e w) ≤ F e w) (mem_span_singleton_self _)

theorem nw : ‖e w‖ = 1 := e.norm_eq_one w

theorem ho : ⟪e w,u e w⟫_ℂ = 0 := by
  rw [u, inner_smul_right,inner_sum]
  simp [orthonormal_iff_ite.mp e.orthonormal]

theorem sum_sq {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
    (f : Fin n → Y) (h : ∀ i j, i ≠ j → ⟪f i,f j⟫_ℂ = 0) (s : Finset (Fin n)) :
    ‖∑ i ∈ s, f i‖^2 = ∑ i ∈ s, ‖f i‖^2 := by
  apply Complex.ofReal_injective
  have hh (z : Y) : ⟪z,z⟫_ℂ = ((‖z‖^2:ℝ) : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K,Complex.ofReal_pow]; rfl
  rw [← hh, sum_inner, Complex.ofReal_sum]
  refine sum_congr rfl ?_
  intro i hi
  rw [inner_sum,sum_eq_single_of_mem i hi (fun j _ hj => h i j hj.symm),
    hh]

theorem pos (hn : 2 ≤ n) : 0 < (n:ℝ)-1 := by
  have : (2:ℝ) ≤ n := by exact_mod_cast hn
  linarith

theorem nu (hn : 2 ≤ n) : ‖u e w‖ = 1 := by
  have hp := pos hn
  have he := sum_sq e (fun _ _ h => e.orthonormal.2 h) (univ.erase w)
  simp only [e.norm_eq_one,one_pow,sum_const,card_erase_of_mem (mem_univ w),
    card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at he
  rw [Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_one] at he
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [u,norm_smul,mul_pow,he,norm_inv,Complex.norm_real, Real.norm_eq_abs,
    inv_pow,sq_abs,Real.sq_sqrt hp.le,inv_mul_cancel₀ hp.ne',one_pow]

theorem total_eq (hn : 2 ≤ n) :
    total e = (√((n:ℝ)-1) : ℂ) • u e w + e w := by
  have hp := pos hn
  have hq : (√((n:ℝ)-1) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  rw [u,smul_inv_smul₀ hq]
  exact (sum_erase_add univ e (mem_univ w)).symm

theorem A_apply (x : E) : A e w x = ⟪total e,x⟫_ℂ • total e - x +
    (n:ℂ) • (⟪e w,x⟫_ℂ • e w) := rfl

theorem hA (hn : 2 ≤ n) (x : E) (_hx : x ∈ F e w) : A e w x ∈ F e w := by
  have ht : total e ∈ F e w := by
    rw [total_eq e w hn]
    exact add_mem (smul_mem _ _ (hu e w)) (hw e w)
  rw [A_apply]
  exact add_mem (sub_mem (smul_mem _ _ ht) _hx) (smul_mem _ _ (smul_mem _ _ (hw e w)))

theorem hQ (hn : 2 ≤ n) (x : E) (hx : x ∈ (F e w)ᗮ) : A e w x = -x := by
  have ht : total e ∈ F e w := by
    rw [total_eq e w hn]
    exact add_mem (smul_mem _ _ (hu e w)) (hw e w)
  have h := (mem_orthogonal _ _).mp hx
  rw [A_apply,h _ ht,h _ (hw e w)]
  simp

theorem hopping_eq (hn : 2 ≤ n) : √(n:ℝ) * hopping n = √((n:ℝ)-1) := by
  have h : 0 < n := by omega
  rw [hopping,← Real.sqrt_mul (by positivity)]
  congr 1
  field_simp

theorem start_uniform (hn : 2 ≤ n) : start n (u e w) (e w) = Clique.uniform e := by
  have h : 0 < n := by omega
  change start n (u e w) (e w) = (√(n:ℝ) : ℂ)⁻¹ • total e
  rw [total_eq e w hn,← hopping_eq hn,Complex.ofReal_mul,smul_add,← smul_smul,
    inv_smul_smul₀ (Complex.ofReal_ne_zero.mpr (by positivity : √(n:ℝ) ≠ 0))]
  simp [start, one_div]

theorem hm (hind : ∀ i j, i ≠ j → ⟪V (e i),V (e j)⟫_ℂ = 0) {M : ℝ}
    (hm0 : ∀ i, ‖V (e i)‖^2 ≤ M) (hp : 0 ≤ M) : ‖V‖^2 ≤ M := by
  apply (Real.le_sqrt (norm_nonneg _) hp).mp
  apply ContinuousLinearMap.opNorm_le_bound _ (sqrt_nonneg _)
  intro x
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  let f (i : Fin n) := ⟪e i,x⟫_ℂ • V (e i)
  have hv : V x = ∑ i, f i := by
    simpa only [map_sum,map_smul,e.repr_apply_apply,f] using (congrArg V (e.sum_repr x)).symm
  have hf (i j : Fin n) (h : i ≠ j) : ⟪f i,f j⟫_ℂ = 0 := by
    simp [f,inner_smul_left,inner_smul_right,hind i j h]
  rw [hv,sum_sq f hf,mul_pow,sq_sqrt hp,← e.sum_sq_norm_inner_right x,Finset.mul_sum]
  refine sum_le_sum fun i _ => ?_
  unfold f
  rw [norm_smul,mul_pow,mul_comm]
  exact mul_le_mul_of_nonneg_right (hm0 i) (sq_nonneg _)

theorem projection (hn : 2 ≤ n) (x : E) :
    (F e w).starProjection x = ⟪u e w,x⟫_ℂ • u e w + ⟪e w,x⟫_ℂ • e w := by
  let y := ⟪u e w,x⟫_ℂ • u e w + ⟪e w,x⟫_ℂ • e w
  have hy : y ∈ F e w := add_mem (smul_mem _ _ (hu e w)) (smul_mem _ _ (hw e w))
  have hy' : x-y ∈ (F e w)ᗮ := by
    apply (mem_orthogonal _ _).mpr
    intro z hz
    obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hz
    obtain ⟨c,rfl⟩ := mem_span_singleton.mp ha
    obtain ⟨d,rfl⟩ := mem_span_singleton.mp hb
    simp [inner_add_left,inner_smul_left,inner_sub_right,y,inner_add_right,inner_smul_right,
      ho e w,inner_eq_zero_symm.mp (ho e w),nu e w hn]
    ring
  have h := ((F e w).starProjection_apply_eq_zero_iff).mpr hy'
  rw [map_sub,starProjection_eq_self_iff.mpr hy,sub_eq_zero] at h
  exact h

theorem vu_load (hn : 2 ≤ n) (hind : ∀ i j, i ≠ j → ⟪V (e i),V (e j)⟫_ℂ = 0) :
    ‖V (u e w)‖^2 = mu e w V := by
  rw [u,map_smul,map_sum,norm_smul,mul_pow,norm_inv,Complex.norm_real, Real.norm_eq_abs,
    inv_pow,sq_abs,Real.sq_sqrt (pos hn).le,sum_sq _ hind,mu,div_eq_mul_inv,mul_comm]

theorem vu_orth (hind : ∀ i j, i ≠ j → ⟪V (e i),V (e j)⟫_ℂ = 0) :
    ⟪V (e w),V (u e w)⟫_ℂ = 0 := by
  rw [u,map_smul,map_sum,inner_smul_right,inner_sum,
    sum_eq_zero (fun i hi => hind w i (mem_erase.mp hi).1.symm), mul_zero]

theorem Au (hn : 2 ≤ n) : A e w (u e w) =
    ((n:ℂ)-2) • u e w + (√((n:ℝ)-1) : ℂ) • e w := by
  rw [A_apply,total_eq e w hn, inner_add_left,inner_smul_left, ho]
  have hsq : (√((n:ℝ)-1) : ℂ)^2 = (n:ℂ)-1 := by
    rw [← Complex.ofReal_pow,sq_sqrt (pos hn).le]; push_cast; rfl
  simp only [inner_self_eq_norm_sq_to_K,nu e w hn]
  change ((starRingEnd ℂ) (√((n:ℝ)-1) : ℂ) * ((1:ℝ):ℂ)^2 + 0) •
    ((√((n:ℝ)-1) : ℂ) • u e w + e w) - u e w + (n:ℂ) • ((0:ℂ) • e w) = _
  rw [Complex.conj_ofReal,Complex.ofReal_one,one_pow,mul_one,add_zero,smul_add,
    smul_smul,← sq,hsq]
  module

theorem Aw (hn : 2 ≤ n) : A e w (e w) =
    (√((n:ℝ)-1) : ℂ) • u e w + (n:ℂ) • e w := by
  rw [A_apply,total_eq e w hn,inner_add_left,inner_smul_left,inner_eq_zero_symm.mp (ho e w)]
  simp

theorem hcu (hn : 2 ≤ n) (hind : ∀ i j, i ≠ j → ⟪V (e i),V (e j)⟫_ℂ = 0) :
    (F e w).starProjection (A e w (u e w) + (n : ℂ)⁻¹ • V.adjoint (V (u e w))) =
      (((n : ℝ)-2+mu e w V/n : ℝ) : ℂ) • u e w +
      ((√(n : ℝ) * hopping n : ℝ) : ℂ) • e w := by
  have hv : ⟪V (u e w),V (u e w)⟫_ℂ = (mu e w V : ℂ) := by
    rw [← vu_load e w V hn hind,Complex.ofReal_pow,inner_self_eq_norm_sq_to_K]; rfl
  rw [map_add, map_smul,starProjection_eq_self_iff.mpr (hA e w hn _ (hu e w)),
    Au e w hn,projection e w hn,ContinuousLinearMap.adjoint_inner_right,
    ContinuousLinearMap.adjoint_inner_right,hv,vu_orth e w V hind,hopping_eq hn]
  push_cast
  simp only [div_eq_mul_inv]
  module

theorem hcw (hn : 2 ≤ n) (hind : ∀ i j, i ≠ j → ⟪V (e i),V (e j)⟫_ℂ = 0) :
    (F e w).starProjection (A e w (e w) + (n : ℂ)⁻¹ • V.adjoint (V (e w))) =
      ((√(n : ℝ) * hopping n : ℝ) : ℂ) • u e w +
        (((n : ℝ)+‖V (e w)‖^2/n : ℝ) : ℂ) • e w := by
  have hv : ⟪V (e w),V (e w)⟫_ℂ = ((‖V (e w)‖^2:ℝ) : ℂ) := by
    rw [Complex.ofReal_pow,inner_self_eq_norm_sq_to_K]; rfl
  rw [map_add, map_smul,starProjection_eq_self_iff.mpr (hA e w hn _ (hw e w)),
    Aw e w hn,projection e w hn,ContinuousLinearMap.adjoint_inner_right,
    ContinuousLinearMap.adjoint_inner_right,hv,inner_eq_zero_symm.mp (vu_orth e w V hind),
    hopping_eq hn]
  push_cast
  simp only [div_eq_mul_inv]
  module

end Thread.Load.Geometry
