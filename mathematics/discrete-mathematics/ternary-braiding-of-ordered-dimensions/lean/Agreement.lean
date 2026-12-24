import OneReading
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.l2Space

/-! The Hamiltonian fixes the evolution. A permutation of marked sites
acts on the entire Hilbert basis, including all exterior sites. -/
noncomputable section
open Submodule Set NormedSpace
namespace Thread.Tails
attribute [local instance] InnerProductSpace.complexToReal
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {n : ℕ}

theorem skew_time (H : E →L[ℂ] E) (hH : IsSelfAdjoint H) (t : ℝ) :
    star (t • ((-Complex.I) • H)) = -(t • ((-Complex.I) • H)) := by
  simp [star_smul, hH.star_eq]

/-- The full bounded Schrödinger flow, including the exterior. -/
def evolution (H : E →L[ℂ] E) (hH : IsSelfAdjoint H) (t : ℝ) : E ≃ₗᵢ[ℂ] E := by
  let +nondep : NormedAlgebra ℚ (E →L[ℂ] E) := .restrictScalars ℚ ℂ _
  exact Unitary.linearIsometryEquiv ⟨exp (t • ((-Complex.I) • H)),
    exp_mem_unitary_of_mem_skewAdjoint (skewAdjoint.mem_iff.mpr (skew_time H hH t))⟩

theorem evolution_zero (H : E →L[ℂ] E) (hH : IsSelfAdjoint H) (z : E) :
    evolution H hH 0 z = z := by
  change exp ((0 : ℝ) • ((-Complex.I) • H)) z = z
  simp

theorem evolution_symm (H : E →L[ℂ] E) (hH : IsSelfAdjoint H) (t : ℝ) (z : E) :
    (evolution H hH t).symm z = evolution H hH (-t) z := by
  change star (exp (t • ((-Complex.I) • H))) z = exp ((-t) • ((-Complex.I) • H)) z
  rw [star_exp, skew_time H hH, neg_smul t]

theorem evolution_deriv (H : E →L[ℂ] E) (hH : IsSelfAdjoint H) (z : E) (t : ℝ) :
    HasDerivAt (fun t => evolution H hH t z) ((-Complex.I) • H (evolution H hH t z)) t := by
  let eval := (ContinuousLinearMap.apply ℂ E z).restrictScalars ℝ
  exact eval.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_exp_smul_const' ((-Complex.I) • H) t)

theorem evolution_intertwine (A B : E →L[ℂ] E) (ha : IsSelfAdjoint A) (hb : IsSelfAdjoint B)
    (S : E ≃ₗᵢ[ℂ] E) (h : ∀ z, B (S z) = S (A z)) (t : ℝ) (z : E) :
    evolution B hb t (S z) = S (evolution A ha t z) := by
  let +nondep : NormedAlgebra ℚ (E →L[ℂ] E) := .restrictScalars ℚ ℂ _
  have hs : SemiconjBy (S : E →L[ℂ] E) A B := by
    ext x
    exact (h x).symm
  exact (DFunLike.congr_fun ((hs.smul_right (-Complex.I)).smul_right t).exp_right.eq z).symm

theorem evolution_preserves (H : E →L[ℂ] E) (hH : IsSelfAdjoint H)
    (M : Submodule ℂ E) (hc : IsClosed (M : Set E)) (hk : ∀ x ∈ M, H x ∈ M)
    (t : ℝ) (z : E) (hz : z ∈ M) : evolution H hH t z ∈ M := by
  let T := t • ((-Complex.I) • H)
  have hpow (m : ℕ) : (T ^ m) z ∈ M := by
    induction m with
    | zero => simpa using hz
    | succ m ih =>
      rw [pow_succ']
      change t • ((-Complex.I) • H ((T ^ m) z)) ∈ M
      rw [← Complex.coe_smul]
      exact M.smul_mem _ (M.smul_mem _ (hk _ ih))
  have h := (ContinuousLinearMap.apply ℂ E z).hasSum (exp_series_hasSum_exp' (𝕂 := ℂ) T)
  apply hc.mem_of_tendsto h
  exact Filter.Eventually.of_forall fun s => M.sum_mem fun i _ => M.smul_mem _ (hpow i)

theorem evolution_dark_complement (H : E →L[ℂ] E) (hH : IsSelfAdjoint H)
    (d : Fin n → E) (w : Fin n)
    (dark : ∀ i, H (d i) = Clique.coreColumn d (fun _ => 0) w i)
    (t : ℝ) (z : E) (hz : z ∈ (span ℂ (range d))ᗮ) :
    (evolution H hH t).symm z ∈ (span ℂ (range d))ᗮ := by
  let M := span ℂ (range d)
  have hd (i) : d i ∈ M := subset_span (mem_range_self i)
  have hM : M ≤ M.comap H.toLinearMap := by
    apply span_le.mpr
    rintro _ ⟨i,rfl⟩
    change H (d i) ∈ M
    rw [dark, Clique.coreColumn, Finset.sum_const_zero, add_zero]
    refine M.add_mem (M.sub_mem (M.sum_mem fun j _ => hd j) (M.smul_mem _ (hd i))) ?_
    split
    · exact M.smul_mem _ (hd i)
    · exact M.zero_mem
  rw [evolution_symm]
  refine evolution_preserves H hH Mᗮ M.isClosed_orthogonal ?_ (-t) z hz
  intro x hx
  apply (M.mem_orthogonal _).mpr
  intro y hy
  rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint, hH.star_eq]
  exact (M.mem_orthogonal _).mp hx (H y) (hM hy)

/-- A permutation of the index set acts unitarily on the complete basis. -/
theorem reindex_basis {ι : Type*} (B : HilbertBasis ι ℂ E) (p : Equiv.Perm ι) :
    ∃ S : E ≃ₗᵢ[ℂ] E, ∀ i, S (B i) = B (p i) := by
  classical
  have hd : ⊤ ≤ (span ℂ (range (B ∘ p))).topologicalClosure := by
    rw [p.surjective.range_comp, B.dense_span]
  let B' := HilbertBasis.mk (B.orthonormal.comp p p.injective) hd
  refine ⟨B.repr.trans B'.repr.symm, fun i => ?_⟩
  change B'.repr.symm (B.repr (B i)) = _
  rw [B.repr_self, B'.repr_symm_single]
  simp [B']

omit [CompleteSpace E] in
theorem basis_identifies {ι : Type*} (B : HilbertBasis ι ℂ E) (A D : E →L[ℂ] E)
    (h : ∀ i, A (B i) = D (B i)) (z : E) : A z = D z := by
  have ha := A.hasSum (B.hasSum_repr z)
  have hd := D.hasSum (B.hasSum_repr z)
  simp only [map_smul, h] at ha hd
  exact ha.unique hd

omit [CompleteSpace E] in
theorem projection_fixed (S : E ≃ₗᵢ[ℂ] E) (F : Submodule ℂ E)
    [F.HasOrthogonalProjection] (a : Fin 3 → E) (hf : F ≤ span ℂ (range a))
    (ha : ∀ j, S (a j) = a j) (z : E) :
    F.starProjection (S z) = S (F.starProjection z) := by
  have hfix (x : E) (hx : x ∈ F) : S x = x := by
    refine span_induction (p := fun y _ => S y = y) ?_ (map_zero S) ?_ ?_ (hf hx)
    · rintro _ ⟨i,rfl⟩
      exact ha i
    · intro u v _ _ hu hv
      rw [map_add,hu,hv]
    · intro c u _ hu
      rw [map_smul,hu]
  have hm : S z - z ∈ Fᗮ := by
    apply (F.mem_orthogonal _).mpr
    intro y hy
    have h := S.inner_map_map y z
    rw [hfix y hy] at h
    rw [inner_sub_right, h, sub_self]
  have h := F.starProjection_apply_eq_zero_iff.mpr hm
  rw [map_sub, sub_eq_zero] at h
  rw [h,hfix _ (F.starProjection_apply_mem _)]

abbrev Address (n : ℕ) := (Bool × Fin n) ⊕ (Fin 3 × ℕ)

/-- Exchanging marked vertices on both sign sectors leaves the heads
and every point on every ray fixed. -/
theorem exchange_mark (H : Fin n → E →L[ℂ] E) (F : Submodule ℂ E)
    [F.HasOrthogonalProjection] (e : Bool → Fin n → E) (a : Fin 3 → E)
    (ray : Fin 3 → ℕ → E) (B : HilbertBasis (Address n) ℂ E)
    (be : ∀ b i, B (.inl (b,i)) = e b i)
    (br : ∀ j k, B (.inr (j,k)) = ray j k)
    (ra : ∀ j, ray j 0 = a j) (hf : F ≤ span ℂ (range a))
    (he : ∀ w b i, H w (e b i) =
      (∑ j, e b j) - (n : ℂ) • e b i + (if i = w then (n : ℂ) • e b i else 0)
        + (if b then 0 else ∑ j, a j))
    (ha : ∀ w j, H w (a j) = (∑ i, e false i) - a j + ray j 1)
    (hr : ∀ w j k, H w (ray j (k+1)) =
      ray j k + ray j (k+2) - ((n : ℂ)-1) • ray j (k+1))
    (w₀ w : Fin n) :
    ∃ S : E ≃ₗᵢ[ℂ] E, S (Clique.uniform (e false)) = Clique.uniform (e false) ∧
      (∀ z, F.starProjection (S z) = S (F.starProjection z)) ∧
      (∀ z, H w (S z) = S (H w₀ z)) := by
  let p := Equiv.swap w₀ w
  let σ : Equiv.Perm (Address n) :=
    Equiv.sumCongr (Equiv.prodCongr (Equiv.refl Bool) p) (Equiv.refl _)
  obtain ⟨S,h⟩ := reindex_basis B σ
  have se (b i) : S (e b i) = e b (p i) := by
    rw [← be, ← be, h]
    rfl
  have sr (j k) : S (ray j k) = ray j k := by
    rw [← br, h]
    rfl
  have sa (j) : S (a j) = a j := by rw [← ra,sr]
  have ss (b) : S (∑ i, e b i) = ∑ i, e b i := by
    simp only [map_sum,se,Equiv.sum_comp p (e b)]
  have eq (i) : p i = w ↔ i = w₀ := by
    exact (show p i = w ↔ p i = p w₀ by rw [show p w₀ = w from Equiv.swap_apply_left _ _]).trans
      p.injective.eq_iff
  refine ⟨S, by rw [Clique.uniform,map_smul,ss], projection_fixed S F a hf sa, ?_⟩
  apply basis_identifies B ((H w).comp (S : E →L[ℂ] E)) ((S : E →L[ℂ] E).comp (H w₀))
  intro i
  change H w (S (B i)) = S (H w₀ (B i))
  rcases i with ⟨b,i⟩ | ⟨j,k⟩
  · rw [be, se, he, he, map_add, map_add, map_sub, ss]
    simp only [eq, map_smul, se, apply_ite S, map_zero, map_sum, sa]
  · rw [br, sr]
    cases k with
    | zero => rw [ra,ha,ha,map_add,map_sub,ss,sa,sr]
    | succ k => rw [hr,hr,map_sub,map_add,map_smul,sr,sr,sr]

/-- One clock for all marked vertices and both signs, from the Hamiltonian
columns and the static measurement geometry. -/
theorem agreement {n : ℕ} (hn : 2 ≤ n) (w₀ : Fin n)
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (embed : ((ι → Bool) → ℂ) →ₗ[ℂ] E)
    (H : Fin n → E →L[ℂ] E) (hH : ∀ w, IsSelfAdjoint (H w))
    (K C : E →L[ℂ] E) (F P : Submodule ℂ E)
    [F.HasOrthogonalProjection] [P.HasOrthogonalProjection]
    (e : Bool → Fin n → E) (a : Fin 3 → E)
    (oe : Orthonormal ℂ (e false)) (oa : Orthonormal ℂ a)
    (launch : ∀ b, embed (ghz ι b) = Clique.uniform (e b))
    (J : Interaction.Junction (generator (H w₀)) (generator K)
      (C.restrictScalars ℝ) (F.starProjection.restrictScalars ℝ))
    (bright : ∀ i, K (e false i) = Clique.coreColumn (e false) a w₀ i)
    (heads : ∀ j, K (a j) = (∑ i, e false i) - a j)
    (ce : ∀ i, C (e false i) = e false i) (ca : ∀ j, C (a j) = a j)
    (fe : ∀ b i, F.starProjection (e b i) = 0)
    (fa : ∀ j, F.starProjection (a j) = a j)
    (hF : F ≤ (span ℂ (range (e true)))ᗮ)
    (hP : ∀ z ∈ (span ℂ (range (e true)))ᗮ, P.starProjection z ∈ (span ℂ (range (e true)))ᗮ)
    (hline : P ⊓ (span ℂ (range (e true)))ᗮ ≤ ℂ ∙ Clique.uniform (e false))
    (hl : ∀ b, Clique.uniform (e b) ∈ P)
    (ray : Fin 3 → ℕ → E) (B : HilbertBasis (Address n) ℂ E)
    (be : ∀ b i, B (.inl (b,i)) = e b i)
    (br : ∀ j k, B (.inr (j,k)) = ray j k)
    (ra : ∀ j, ray j 0 = a j) (hf : F ≤ span ℂ (range a))
    (he : ∀ w b i, H w (e b i) =
      (∑ j, e b j) - (n : ℂ) • e b i + (if i = w then (n : ℂ) • e b i else 0)
        + (if b then 0 else ∑ j, a j))
    (ha : ∀ w j, H w (a j) = (∑ i, e false i) - a j + ray j 1)
    (hr : ∀ w j k, H w (ray j (k+1)) =
      ray j k + ray j (k+2) - ((n : ℂ)-1) • ray j (k+1)) :
    ∃ t ∈ Ioo 0 (crossEnd n), ∀ (w : Fin n) (i : ι) (answer b : Bool),
      Echo.echo (evolution (H w) (hH w) t) F (Echo.select P answer (Echo.echo (evolution (H w) (hH w) t) F (embed (ghz ι b)))) =
      embed (unbraid i (branch i answer (braid i (ghz ι b)))) := by
  have dark (w i : Fin n) :
      H w (e true i) = Clique.coreColumn (e true) (fun _ => 0) w i := by
    simp [he, Clique.coreColumn]
  choose S hs hp hS using exchange_mark H F e a ray B be br ra hf he ha hr w₀
  exact one_reading hn w₀ embed (fun w => evolution (H w) (hH w)) H K C F P
    (span ℂ (range (e true)))ᗮ e a oe oa launch J bright heads dark ce ca fe fa
    (fun w => evolution_zero _ (hH w)) (fun w => evolution_deriv _ (hH w))
    hF (fun w => evolution_dark_complement _ (hH w) (e true) w (dark w)) hP hline hl
    S hs hp (fun w => evolution_intertwine _ _ (hH w₀) (hH w) (S w) (hS w))

end Thread.Tails
