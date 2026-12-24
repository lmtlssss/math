import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# A coherent readout on an arbitrary complex Hilbert space

The forward walk is a unitary `U`. The entrance modes span `F`. The
measurement resolves the launch subspace `P` and its orthogonal complement.
The bright sector `L` can have any dimension, including infinite dimension.
Only its intersection with the launch subspace needs to be one-dimensional.
-/
noncomputable section
open scoped InnerProductSpace
open Submodule
namespace Thread.Echo

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable (U : E ≃ₗᵢ[ℂ] E) (F P : Submodule ℂ E)
variable [F.HasOrthogonalProjection] [P.HasOrthogonalProjection]

/-- Propagate forward, flip the phases on the entrances and undo the walk. -/
def echo : E ≃ₗᵢ[ℂ] E := (U.trans Fᗮ.reflection).trans U.symm

theorem echo_apply (x : E) :
    echo U F x = x - (U.symm (F.starProjection (U x)) + U.symm (F.starProjection (U x))) := by
  change U.symm (Fᗮ.reflection (U x)) = _
  rw [F.reflection_orthogonal_apply, reflection_apply, two_smul, neg_sub, map_sub,
    U.symm_apply_apply, map_add]

theorem involution (x : E) : echo U F (echo U F x) = x := by
  change U.symm (Fᗮ.reflection (U (U.symm (Fᗮ.reflection (U x))))) = x
  rw [U.apply_symm_apply, reflection_reflection, U.symm_apply_apply]

theorem dark (x : E) (h : F.starProjection (U x) = 0) : echo U F x = x := by
  simp [echo_apply,h]

/-- Squared norm at the entrances as an overlap at the launch. -/
theorem overlap (x : E) :
    inner ℂ x (U.symm (F.starProjection (U x))) = ((‖F.starProjection (U x)‖ ^ 2 : ℝ) : ℂ) := by
  rw [← U.inner_map_eq_flip]
  calc
    _ = inner ℂ (F.starProjection (U x)) (F.starProjection (U x)) := by
      rw [F.inner_starProjection_left_eq_right,
        starProjection_eq_self_iff.mpr (F.starProjection_apply_mem (U x))]
    _ = _ := by rw [inner_self_eq_norm_sq_to_K,Complex.ofReal_pow]; rfl

/-- Sector hypotheses give the actual projection, including its phase. -/
theorem bright_component (L : Submodule ℂ E)
    (hF : F ≤ L) (hU : ∀ y ∈ L, U.symm y ∈ L)
    (hP : ∀ y ∈ L, P.starProjection y ∈ L)
    (x : E) (hline : P ⊓ L ≤ ℂ ∙ x) (hx : x ∈ P) (hn : ‖x‖ = 1) :
    P.starProjection (U.symm (F.starProjection (U x))) =
      ((‖F.starProjection (U x)‖ ^ 2 : ℝ) : ℂ) • x := by
  let y := U.symm (F.starProjection (U x))
  have hy : y ∈ L := hU _ (hF (F.starProjection_apply_mem _))
  have hpy : P.starProjection y ∈ ℂ ∙ x := hline ⟨P.starProjection_apply_mem y,hP _ hy⟩
  calc
    P.starProjection y = (ℂ ∙ x).starProjection (P.starProjection y) :=
      (starProjection_eq_self_iff.mpr hpy).symm
    _ = inner ℂ x y • x := by
      rw [starProjection_unit_singleton ℂ hn, ← P.inner_starProjection_left_eq_right,
        starProjection_eq_self_iff.mpr hx]
    _ = _ := by rw [show inner ℂ x y = _ from overlap U F x]

theorem bright_reading (L : Submodule ℂ E)
    (hF : F ≤ L) (hU : ∀ y ∈ L, U.symm y ∈ L)
    (hP : ∀ y ∈ L, P.starProjection y ∈ L)
    (x : E) (hline : P ⊓ L ≤ ℂ ∙ x) (hx : x ∈ P) (hn : ‖x‖ = 1) :
    P.starProjection (echo U F x) = (((1 - 2 * ‖F.starProjection (U x)‖ ^ 2 : ℝ)) : ℂ) • x := by
  rw [echo_apply, map_sub, map_add, starProjection_eq_self_iff.mpr hx,
    bright_component U F P L hF hU hP x hline hx hn,
    Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_mul,
    Complex.ofReal_ofNat, sub_smul, one_smul, mul_smul, two_smul]

theorem wrong_probability (L : Submodule ℂ E)
    (hF : F ≤ L) (hU : ∀ y ∈ L, U.symm y ∈ L)
    (hP : ∀ y ∈ L, P.starProjection y ∈ L)
    (x : E) (hline : P ⊓ L ≤ ℂ ∙ x) (hx : x ∈ P) (hn : ‖x‖ = 1)
    (ε : ℝ) (hε : ‖F.starProjection (U x)‖ ^ 2 = 1 / 2 + ε) :
    ‖P.starProjection (echo U F x)‖ ^ 2 = 4 * ε ^ 2 := by
  rw [bright_reading U F P L hF hU hP x hline hx hn, hε, norm_smul, hn, mul_one,
    Complex.norm_real, Real.norm_eq_abs, sq_abs]
  ring

/-- Keep the entire selected subspace, with no finer measurement. -/
def select (a : Bool) (y : E) : E :=
  if a then P.starProjection y else y - P.starProjection y

theorem select_false (y : E) : select P false y = Pᗮ.starProjection y := by
  simp [select]

/-- Both unnormalized branches, with the classical result retained. -/
theorem recover (L : Submodule ℂ E)
    (hF : F ≤ L) (hU : ∀ y ∈ L, U.symm y ∈ L)
    (hP : ∀ y ∈ L, P.starProjection y ∈ L)
    (ψ : Bool → E) (hline : P ⊓ L ≤ ℂ ∙ ψ false)
    (hx : ∀ b, ψ b ∈ P) (hn : ‖ψ false‖ = 1)
    (hd : F.starProjection (U (ψ true)) = 0)
    (hc : ‖F.starProjection (U (ψ false))‖ ^ 2 = 1 / 2)
    (a b : Bool) :
    echo U F (select P a (echo U F (ψ b))) = if a = b then ψ b else 0 := by
  have h0 : P.starProjection (echo U F (ψ false)) = 0 := by
    rw [bright_reading U F P L hF hU hP _ hline (hx false) hn, hc]
    norm_num
  have h1 : P.starProjection (ψ true) = ψ true := starProjection_eq_self_iff.mpr (hx true)
  have h2 := dark U F _ hd
  cases b <;> cases a <;> simp [select,h0,h1,h2,involution]

/-- One time works simultaneously for either input and either measured outcome.
The witness can be supplied by a continuous crossing theorem. -/
theorem recover_at_crossing (L : Submodule ℂ E) (V : ℝ → E ≃ₗᵢ[ℂ] E)
    (hF : F ≤ L) (hU : ∀ t, ∀ y ∈ L, (V t).symm y ∈ L)
    (hP : ∀ y ∈ L, P.starProjection y ∈ L)
    (ψ : Bool → E) (hline : P ⊓ L ≤ ℂ ∙ ψ false)
    (hx : ∀ b, ψ b ∈ P) (hn : ‖ψ false‖ = 1)
    (hd : ∀ t, F.starProjection (V t (ψ true)) = 0)
    {T : ℝ} (hc : ∃ t ∈ Set.Ioo 0 T, ‖F.starProjection (V t (ψ false))‖ ^ 2 = 1 / 2) :
    ∃ t ∈ Set.Ioo 0 T, ∀ a b : Bool,
      echo (V t) F (select P a (echo (V t) F (ψ b))) = if a = b then ψ b else 0 := by
  obtain ⟨t, ht, hhalf⟩ := hc
  exact ⟨t, ht, recover (V t) F P L hF (hU t) hP ψ hline hx hn (hd t) hhalf⟩

end Thread.Echo
