import OneReading

/-! Identify the two addressable signs with the launch plane. The whole
subspace calculation uses just orthogonality of the two vertex families. -/
noncomputable section
namespace Thread.Launch
open Submodule Clique
open scoped ComplexConjugate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {n : ℕ} (e : Bool → Fin n → E)

def plane : Submodule ℂ E := (ℂ ∙ uniform (e false)) ⊔ (ℂ ∙ uniform (e true))
def sector : Submodule ℂ E := (span ℂ (Set.range (e true)))ᗮ

instance : FiniteDimensional ℂ (plane e) := by unfold plane; infer_instance

theorem inside (b : Bool) : uniform (e b) ∈ plane e := by
  cases b
  · exact (le_sup_left : (ℂ ∙ uniform (e false)) ≤ plane e) (mem_span_singleton_self _)
  · exact (le_sup_right : (ℂ ∙ uniform (e true)) ≤ plane e) (mem_span_singleton_self _)

theorem dark_mem : uniform (e true) ∈ span ℂ (Set.range (e true)) := by
  apply Submodule.smul_mem
  exact Submodule.sum_mem _ (fun i _ => subset_span (Set.mem_range_self i))

theorem orth {x : E} (hx : ∀ i, inner ℂ (e true i) x = 0) : x ∈ sector e := by
  apply (mem_orthogonal _ _).mpr
  intro y hy
  induction hy using Submodule.span_induction with
  | mem y h => obtain ⟨i,rfl⟩ := h; exact hx i
  | zero => exact inner_zero_left _
  | add y z _ _ h k => rw [inner_add_left,h,k,add_zero]
  | smul r y _ h => rw [inner_smul_left,h,mul_zero]

theorem bright (h : ∀ i j, inner ℂ (e true i) (e false j) = 0) :
    (ℂ ∙ uniform (e false)) ≤ sector e := by
  intro x hx
  obtain ⟨r,rfl⟩ := mem_span_singleton.mp hx
  apply Submodule.smul_mem
  apply Submodule.smul_mem
  exact Submodule.sum_mem _ fun j _ => orth e fun i => h i j

theorem line (h : ∀ i j, inner ℂ (e true i) (e false j) = 0)
    {x : E} (hx : x ∈ plane e) (ho : inner ℂ (uniform (e true)) x = 0) :
    x ∈ ℂ ∙ uniform (e false) := by
  obtain ⟨y,hy,z,hz,rfl⟩ := Submodule.mem_sup.mp hx
  have hu := (mem_orthogonal _ _).mp (bright e h hy) _ (dark_mem e)
  rw [inner_add_right,hu,zero_add] at ho
  obtain ⟨r,rfl⟩ := mem_span_singleton.mp hz
  have he := congrArg (fun u : ℂ => conj r * u) ho
  rw [← inner_smul_left, mul_zero, inner_self_eq_zero] at he
  rw [he,add_zero]
  exact hy

theorem inter (h : ∀ i j, inner ℂ (e true i) (e false j) = 0) :
    plane e ⊓ sector e ≤ ℂ ∙ uniform (e false) := by
  intro x hx
  exact line e h hx.1 ((mem_orthogonal _ _).mp hx.2 _ (dark_mem e))

theorem preserved [CompleteSpace E] (h : ∀ i j, inner ℂ (e true i) (e false j) = 0)
    (x : E) (hx : x ∈ sector e) : (plane e).starProjection x ∈ sector e := by
  apply bright e h
  apply line e h ((plane e).starProjection_apply_mem x)
  rw [← (plane e).inner_starProjection_left_eq_right,
      starProjection_eq_self_iff.mpr (inside e true)]
  exact (mem_orthogonal _ _).mp hx _ (dark_mem e)

variable (ι : Type) [Fintype ι] [DecidableEq ι]
def coordinate (b : Bool) : ((ι → Bool) → ℂ) →ₗ[ℂ] ℂ where
  toFun f := ∑ c, f c * conj (ghz ι b c)
  map_add' f g := by simp only [Pi.add_apply,add_mul,Finset.sum_add_distrib]
  map_smul' r f := by simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,
    Finset.mul_sum,mul_assoc]

theorem coord [Nonempty ι] (b c : Bool) :
    coordinate ι b (ghz ι c) = if b = c then 1 else 0 := by
  change (∑ x, ghz ι c x * conj (ghz ι b x)) = _
  by_cases h : b = c
  · subst b
    simp only [Complex.mul_conj,Complex.normSq_eq_norm_sq,← Complex.ofReal_sum,
      ghz_norm,Complex.ofReal_one,ite_true]
  rw [ite_eq_right h]
  cases b <;> cases c
  · contradiction
  · have hc := congrArg (starRingEnd ℂ) (ghz_orthogonal ι)
    simpa only [map_sum,map_mul,starRingEnd_self_apply,map_zero,mul_comm] using hc
  · exact ghz_orthogonal ι
  · contradiction

def embed : ((ι → Bool) → ℂ) →ₗ[ℂ] E :=
  (coordinate ι false).smulRight (uniform (e false)) +
  (coordinate ι true).smulRight (uniform (e true))

theorem send [Nonempty ι] (b : Bool) : embed e ι (ghz ι b) = uniform (e b) := by
  cases b <;> simp [embed,coord]
end Thread.Launch
