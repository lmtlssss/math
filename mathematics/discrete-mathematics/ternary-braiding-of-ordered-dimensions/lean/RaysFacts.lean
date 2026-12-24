import Rays
noncomputable section
open InnerProductSpace Submodule
namespace Thread.Rays
variable {n : ℕ}

theorem inner_e_e (b c : Bool) (i k : Fin n) :
    inner ℂ (e b i) (e c k) = if b = c ∧ i = k then 1 else 0 := by
  simp [e, lp.inner_single_left, lp.single_apply, Pi.single_apply, RCLike.inner_apply]

theorem inner_e_a (b : Bool) (i : Fin n) (j : Fin 3) : inner ℂ (e b i) (a n j) = 0 := by
  simp [e, a, ray, lp.inner_single_left, lp.single_apply]

theorem inner_a_e (j : Fin 3) (b : Bool) (i : Fin n) : inner ℂ (a n j) (e b i) = 0 :=
  inner_eq_zero_symm.mp (inner_e_a b i j)

theorem inner_a_a (n : ℕ) (j k : Fin 3) :
    inner ℂ (a n j) (a n k) = if j = k then 1 else 0 := by
  simp [a, ray, lp.inner_single_left, lp.single_apply, Pi.single_apply, RCLike.inner_apply]

theorem orthonormal_e (n : ℕ) (b : Bool) : Orthonormal ℂ (e (n:=n) b) := by
  rw [orthonormal_iff_ite]
  simp [inner_e_e]

theorem orthonormal_a (n : ℕ) : Orthonormal ℂ (a n) :=
  orthonormal_iff_ite.mpr (inner_a_a n)

theorem F_e (b : Bool) (i : Fin n) : (F n).starProjection (e b i) = 0 := by
  rw [starProjection_apply_eq_zero_iff, mem_orthogonal]
  intro u hu
  induction hu using Submodule.span_induction with
  | mem u hu => obtain ⟨j,rfl⟩ := hu; exact inner_a_e j b i
  | zero => exact inner_zero_left _
  | add _ _ _ _ hx hy => rw [inner_add_left,hx,hy,add_zero]
  | smul _ _ _ hx => rw [inner_smul_left,hx,mul_zero]

theorem F_a (n : ℕ) (j : Fin 3) : (F n).starProjection (a n j) = a n j :=
  starProjection_eq_self_iff.mpr (subset_span ⟨j,rfl⟩)

theorem C_e (b : Bool) (i : Fin n) : C n (e b i) = e b i := by
  apply starProjection_eq_self_iff.mpr
  apply subset_span
  left
  cases b
  · exact Or.inl ⟨i,rfl⟩
  · exact Or.inr ⟨i,rfl⟩

theorem C_a (n : ℕ) (j : Fin 3) : C n (a n j) = a n j :=
  starProjection_eq_self_iff.mpr (subset_span (Or.inr ⟨j,rfl⟩))

theorem C_tail (n : ℕ) (j : Fin 3) (k : ℕ) : C n (ray n j (k+1)) = 0 := by
  rw [C,starProjection_apply_eq_zero_iff, mem_orthogonal]
  intro u hu
  induction hu using Submodule.span_induction with
  | mem u hu =>
    rcases hu with ((⟨i,rfl⟩ | ⟨i,rfl⟩) | ⟨i,rfl⟩) <;>
      simp [e, a, ray, lp.inner_single_left, lp.single_apply]
  | zero => exact inner_zero_left _
  | add _ _ _ _ hx hy => rw [inner_add_left,hx,hy,add_zero]
  | smul _ _ _ hx => rw [inner_smul_left,hx,mul_zero]

theorem C_C (z : Space n) : C n (C n z) = C n z :=
  starProjection_eq_self_iff.mpr ((ret n).starProjection_apply_mem z)

theorem C_F (z : Space n) : C n ((F n).starProjection z) = (F n).starProjection z :=
  starProjection_eq_self_iff.mpr
    (span_mono (Set.subset_union_right) ((F n).starProjection_apply_mem z))

theorem F_C (z : Space n) : (F n).starProjection (C n z) = (F n).starProjection z := by
  apply ext_inner_right ℂ
  intro v
  change inner ℂ ((F n).starProjection ((ret n).starProjection z)) v = _
  have h (U : Submodule ℂ (Space n)) [U.HasOrthogonalProjection] (x y : Space n) :
      inner ℂ (U.starProjection x) y = inner ℂ x (U.starProjection y) :=
    starProjection_isSymmetric U x y
  rw [h,h,h,show (ret n).starProjection ((F n).starProjection v) = _ from C_F v]

theorem D_apply (z : Space n) : D n z = z - C n z := starProjection_orthogonal_val _
theorem C_D (z : Space n) : C n (D n z) = 0 := by rw [D_apply,map_sub,C_C,sub_self]
theorem D_C (z : Space n) : D n (C n z) = 0 := by rw [D_apply,C_C,sub_self]

end Thread.Rays
