import ThreeTails
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-! Two sign sectors of a finite complete graph and three semi-infinite paths.
Site zero is the head of a path. Only the bright sector meets the heads. -/
noncomputable section
open scoped ENNReal
open InnerProductSpace Submodule
namespace Thread.Rays
abbrev Site (n : ℕ) := (Bool × Fin n) ⊕ (Fin 3 × ℕ)
abbrev Space (n : ℕ) := lp (fun _ : Site n => ℂ) 2
variable {n : ℕ}

def e (b : Bool) (i : Fin n) : Space n := lp.single 2 (.inl (b,i)) 1
def ray (n : ℕ) (j : Fin 3) (k : ℕ) : Space n := lp.single 2 (.inr (j,k)) 1
def a (n : ℕ) (j : Fin 3) : Space n := ray n j 0
def F (n : ℕ) : Submodule ℂ (Space n) := span ℂ (Set.range (a n))
def ret (n : ℕ) : Submodule ℂ (Space n) :=
  span ℂ (Set.range (e (n:=n) false) ∪ Set.range (e true) ∪ Set.range (a n))

instance (n : ℕ) : FiniteDimensional ℂ (F n) :=
  FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
instance (n : ℕ) : FiniteDimensional ℂ (ret n) :=
  FiniteDimensional.span_of_finite ℂ (((Set.finite_range _).union
    (Set.finite_range _)).union (Set.finite_range _))

def C (n : ℕ) := (ret n).starProjection
def D (n : ℕ) := (ret n)ᗮ.starProjection

def step : Site n → Site n
  | .inl p => .inl p
  | .inr (j,k) => .inr (j,k+1)

theorem inj : Function.Injective (step (n:=n)) := by
  rintro (p|⟨j,k⟩) (q|⟨i,m⟩) <;> simp [step]

private theorem sq_iff {f : Site n → ℂ} :
    Memℓp f 2 ↔ Summable fun p => ‖f p‖ ^ 2 := by
  rw [memℓp_gen_iff (by simp : 0 < (2 : ℝ≥0∞).toReal)]
  norm_cast

theorem sq_norm (f : Space n) : ‖f‖ ^ 2 = ∑' p, ‖f p‖ ^ 2 := by
  have h := lp.norm_rpow_eq_tsum (by simp : 0 < (2 : ℝ≥0∞).toReal) f
  norm_cast at h

def L0 (n : ℕ) : Space n →ₗ[ℂ] Space n where
  toFun f := ⟨fun i => f (step i), sq_iff.mpr ((sq_iff.mp f.prop).comp_injective inj)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def L (n : ℕ) : Space n →L[ℂ] Space n :=
  (L0 n).mkContinuous 1 fun f => by
    rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), sq_norm, sq_norm]
    exact tsum_comp_le_tsum_of_inj (sq_iff.mp f.prop) (fun _ => sq_nonneg _) inj

def sb (n : ℕ) (b : Bool) : Space n := ∑ i : Fin n, e b i
def sa (n : ℕ) := ∑ j, a n j
def r (u v : Space n) := rankOne ℂ u v

def K0 (w : Fin n) : Space n →L[ℂ] Space n :=
  r (sb n false) (sb n false) + r (sb n true) (sb n true)
  + (n : ℂ) • r (e false w) (e false w) + (n : ℂ) • r (e true w) (e true w)
  - (n : ℂ) • (1 : Space n →L[ℂ] Space n) + ((n : ℂ)-1) • (F n).starProjection
  + r (sa n) (sb n false) + r (sb n false) (sa n)

def K (w : Fin n) := C n * K0 w * C n
def H (w : Fin n) :=
  K w + (F n).starProjection * L n * D n + D n * star (L n) * (F n).starProjection
  + D n * L n * D n + D n * star (L n) * D n - ((n : ℂ)-1) • D n

end Thread.Rays
