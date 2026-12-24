import Coin
import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Unitary evolution on arbitrary square-summable amplitudes

The conditional shift is a bijection of basis labels. Undo it and apply
the conjugate Walsh phase to undo a step. These formulas define a complex
linear isometric equivalence on the full Hilbert space of amplitudes.
-/
noncomputable section
open scoped ComplexConjugate ENNReal InnerProductSpace
namespace Thread

abbrev WalkBasis (ι α : Type) := (ι → α) × (ι → Bool)
abbrev WalkSpace (ι α : Type) := lp (fun _ : WalkBasis ι α => ℂ) 2

namespace UnitaryWalk

variable {ι α : Type} [AddCommGroup α] (v : Bool → α)

/-- The displacement depends on the final coin label. -/
def perm : Equiv.Perm (WalkBasis ι α) where
  toFun p := (fun i => p.1 i + v (p.2 i), p.2)
  invFun p := (fun i => p.1 i - v (p.2 i), p.2)
  left_inv := by rintro ⟨x,c⟩; simp
  right_inv := by rintro ⟨x,c⟩; simp

variable [Fintype ι] [DecidableEq ι] [DecidableEq α] (n q : ℕ)

def step (f : WalkBasis ι α → ℂ) (p : WalkBasis ι α) : ℂ :=
  evolve v (coin n q) (Function.curry f) 1 p.1 p.2

def undo (f : WalkBasis ι α → ℂ) (p : WalkBasis ι α) : ℂ :=
  walshGate (fun w => conj (coinPhase n q p.1 w)) (fun c => f (perm v (p.1,c))) p.2

theorem step_perm (f : WalkBasis ι α → ℂ) (p : WalkBasis ι α) :
    step v n q f (perm v p) = coin n q p.1 (fun c => f (p.1,c)) p.2 := by
  simp [step, evolve, perm]
  rfl

theorem undo_step (f : WalkBasis ι α → ℂ) : undo v n q (step v n q f) = f := by
  funext p
  simp only [undo, step_perm]
  exact congrFun (coin_inverse n q p.1 (fun c => f (p.1,c))) p.2

theorem step_undo (f : WalkBasis ι α → ℂ) : step v n q (undo v n q f) = f := by
  funext y
  obtain ⟨p,rfl⟩ := (perm v).surjective y
  rw [step_perm]
  let g (c : ι → Bool) := f (perm v (p.1,c))
  change walshGate (coinPhase n q p.1)
    (walshGate (fun w => conj (coinPhase n q p.1 w)) g) p.2 = g p.2
  rw [walshGate_comm]
  exact congrFun (coin_inverse n q p.1 g) p.2

omit [Fintype ι] [DecidableEq ι] [DecidableEq α] [AddCommGroup α] in
private theorem sq_iff {f : WalkBasis ι α → ℂ} :
    Memℓp f 2 ↔ Summable fun p => ‖f p‖ ^ 2 := by
  rw [memℓp_gen_iff (by simp : 0 < (2 : ℝ≥0∞).toReal)]
  norm_cast

omit [Fintype ι] [DecidableEq ι] [DecidableEq α] [AddCommGroup α] in
theorem sq_norm (f : WalkSpace ι α) : ‖f‖ ^ 2 = ∑' p, ‖f p‖ ^ 2 := by
  have h := lp.norm_rpow_eq_tsum (by simp : 0 < (2 : ℝ≥0∞).toReal) f
  norm_cast at h

omit [DecidableEq α] [AddCommGroup α] in
private theorem sum_by_site (f : WalkBasis ι α → ℂ) :
    Summable (fun p => ‖f p‖ ^ 2) ↔ Summable (fun x => ∑ c, ‖f (x,c)‖ ^ 2) := by
  rw [summable_prod_of_nonneg (by intro p; exact sq_nonneg _)]
  simp only [tsum_fintype]
  exact ⟨And.right, fun h => ⟨fun _ => (hasSum_fintype _).summable, h⟩⟩

/-- A forward step preserves the domain of the Hilbert norm in both directions. -/
theorem step_mem (f : WalkBasis ι α → ℂ) : Memℓp (step v n q f) 2 ↔ Memℓp f 2 := by
  rw [sq_iff, sq_iff, ← (perm v).summable_iff]
  simp only [Function.comp_def, step_perm]
  rw [sum_by_site, sum_by_site]
  simp only [coin_norm]

theorem step_energy (f : WalkBasis ι α → ℂ) (hf : Memℓp f 2) :
    (∑' p, ‖step v n q f p‖ ^ 2) = ∑' p, ‖f p‖ ^ 2 := by
  have hs := sq_iff.mp ((step_mem v n q f).mpr hf)
  rw [← (perm v).tsum_eq (fun p => ‖step v n q f p‖ ^ 2)]
  change (∑' p, ((fun p => ‖step v n q f p‖ ^ 2) ∘ perm v) p) = _
  rw [(hs.comp_injective (perm v).injective).tsum_prod, (sq_iff.mp hf).tsum_prod]
  apply tsum_congr
  intro x
  simp only [Function.comp_def, step_perm, tsum_fintype]
  exact coin_norm n q x (fun c => f (x,c))

def forward (f : WalkSpace ι α) : WalkSpace ι α :=
  ⟨step v n q f, (step_mem v n q f).mpr (lp.memℓp f)⟩

def reverse (f : WalkSpace ι α) : WalkSpace ι α :=
  ⟨undo v n q f, (step_mem v n q _).mp (by rw [step_undo]; exact lp.memℓp f)⟩

/-- The one-step walk is a unitary operator on the full amplitude space. -/
def unitary : WalkSpace ι α ≃ₗᵢ[ℂ] WalkSpace ι α where
  toFun := forward v n q
  invFun := reverse v n q
  left_inv f := lp.ext (undo_step v n q f)
  right_inv f := lp.ext (step_undo v n q f)
  map_add' f g := by
    apply lp.ext
    funext y
    obtain ⟨p,rfl⟩ := (perm v).surjective y
    change step v n q (⇑f + ⇑g) (perm v p) =
      step v n q f (perm v p) + step v n q g (perm v p)
    rw [step_perm, step_perm, step_perm]
    exact congrFun (coin_add n q p.1 (fun c => f (p.1,c)) (fun c => g (p.1,c))) p.2
  map_smul' z f := by
    apply lp.ext
    funext y
    obtain ⟨p,rfl⟩ := (perm v).surjective y
    change step v n q (z • ⇑f) (perm v p) = z • step v n q f (perm v p)
    rw [step_perm, step_perm]
    exact congrFun (coin_smul n q p.1 z (fun c => f (p.1,c))) p.2
  norm_map' f := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [sq_norm, sq_norm]
    exact step_energy v n q f (lp.memℓp f)

def iter (t : ℕ) : WalkSpace ι α ≃ₗᵢ[ℂ] WalkSpace ι α :=
  (unitary v n q) ^ t

theorem amplitudes (f : WalkSpace ι α) (t : ℕ) :
    (iter v n q t f : WalkBasis ι α → ℂ) =
    Function.uncurry (evolve v (coin n q) (Function.curry f) t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [iter, pow_succ']
    change step v n q (iter v n q t f) = _
    rw [ih]
    rfl

theorem inner_preserved (f g : WalkSpace ι α) (t : ℕ) :
    ⟪iter v n q t f, iter v n q t g⟫_ℂ = ⟪f, g⟫_ℂ :=
  (iter v n q t).inner_map_map f g

/-- Conservation of total probability, expressed in the walk coordinates. -/
theorem conserve (f : (ι → α) → (ι → Bool) → ℂ)
    (hf : Summable fun p : (ι → α) × (ι → Bool) => ‖f p.1 p.2‖ ^ 2) (t : ℕ) :
    (Summable fun p : (ι → α) × (ι → Bool) => ‖evolve v (coin n q) f t p.1 p.2‖ ^ 2) ∧
    (∑' p : (ι → α) × (ι → Bool), ‖evolve v (coin n q) f t p.1 p.2‖ ^ 2) =
    ∑' p : (ι → α) × (ι → Bool), ‖f p.1 p.2‖ ^ 2 := by
  let z : WalkSpace ι α := ⟨Function.uncurry f, sq_iff.mpr hf⟩
  have he : (iter v n q t z : WalkBasis ι α → ℂ) =
      Function.uncurry (evolve v (coin n q) f t) := amplitudes v n q z t
  constructor
  · have hs := sq_iff.mp (lp.memℓp (iter v n q t z))
    rw [he] at hs
    exact hs
  · have hn := sq_norm (iter v n q t z)
    rw [he, LinearIsometryEquiv.norm_map, sq_norm z] at hn
    exact hn.symm

end UnitaryWalk
end Thread
