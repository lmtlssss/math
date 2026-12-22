import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# Finite Gram representation of normalized exponential vectors and first variations

Start with entrywise powers of Gram matrices. Differentiate both arguments of
the positive exponential kernel by finite differences, taking the common
limit only after forming the Gram matrix. This keeps positivity visible.
-/
noncomputable section
namespace Abilitesophi.Coherent
open Matrix Real Filter Topology
open scoped RealInnerProductSpace MatrixOrder

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem exp_psd (x : ι → E) :
    (Matrix.of (fun i j => exp ⟪x i, x j⟫)).PosSemidef := by
  have one : (Matrix.of (fun _ _ : ι => (1:ℝ))).PosSemidef := by
    simpa [Matrix.gram, RCLike.inner_apply] using
      (Matrix.posSemidef_gram ℝ (fun _ : ι => (1:ℝ)))
  let B (n : ℕ) := Matrix.of (fun i j => 1 + ⟪x i, x j⟫ / (n:ℝ))
  have hb (n : ℕ) : (B n).PosSemidef := by
    have eq : B n = Matrix.of (fun _ _ : ι => (1:ℝ)) + (n:ℝ)⁻¹ • Matrix.gram ℝ x := by
      ext i j
      simp [B, div_eq_mul_inv, mul_comm]
    rw [eq]
    exact one.add ((Matrix.posSemidef_gram ℝ x).smul (by positivity))
  let P (n k : ℕ) := Matrix.of (fun i j => (B n i j)^k)
  have hp (n k : ℕ) : (P n k).PosSemidef := by
    induction k with
    | zero => simpa [P] using one
    | succ k ih =>
      have ep : P n (k+1) = P n k ⊙ B n := by
        ext i j
        simp [P, pow_succ]
      rw [ep]
      exact ih.hadamard (hb n)
  have ht : Tendsto (fun n => P n n) atTop
      (𝓝 (Matrix.of (fun i j => exp ⟪x i, x j⟫))) :=
    tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j =>
      Real.tendsto_one_add_div_pow_exp ⟪x i,x j⟫
  exact Matrix.posSemidef_is_closed.mem_of_tendsto ht (Eventually.of_forall fun n => hp n n)

def slopeE (a t : ℝ) := (exp (t * a) - 1) / t

theorem slope_limit (a : ℝ) :
    Tendsto (slopeE a) (𝓝[≠] (0:ℝ)) (𝓝 a) := by
  have h := (((hasDerivAt_id' (0:ℝ)).mul_const a).exp).tendsto_slope_zero
  unfold slopeE
  simpa [smul_eq_mul, div_eq_mul_inv, mul_comm] using h

theorem slope_square (c : ℝ) :
    Tendsto (fun t : ℝ => slopeE c (t^2)) (𝓝[≠] 0) (𝓝 c) := by
  refine (slope_limit c).comp (tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩)
  · simpa using (tendsto_nhdsWithin_of_tendsto_nhds
      ((tendsto_id (x := 𝓝 (0:ℝ))).pow 2) (s := {0}ᶜ))
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact pow_ne_zero 2 (show t ≠ 0 from ht)

def ker (x y h k : E) (a b : ℝ) :=
  exp ⟪x,y⟫ * ((a + ⟪h,y⟫) * (b + ⟪x,k⟫) + ⟪h,k⟫)

def diff (t : ℝ) (x y h k : E) (a b : ℝ) :=
  exp ⟪x,y⟫ * ((a + slopeE ⟪h,y⟫ t) * (b + slopeE ⟪x,k⟫ t) +
    exp (t*⟪h,y⟫) * exp (t*⟪x,k⟫) * slopeE ⟪h,k⟫ (t^2))

theorem diff_limit (x y h k : E) (a b : ℝ) :
    Tendsto (fun t => diff t x y h k a b) (𝓝[≠] (0:ℝ)) (𝓝 (ker x y h k a b)) := by
  have e (u : ℝ) : Tendsto (fun t : ℝ => exp (t*u)) (𝓝[≠] 0) (𝓝 1) := by
    simpa using (((tendsto_id (x := 𝓝 (0:ℝ))).mul_const u).rexp.mono_left
      (nhdsWithin_le_nhds (s := {0}ᶜ)))
  have hh := (((slope_limit ⟪h,y⟫).const_add a).mul
    ((slope_limit ⟪x,k⟫).const_add b)).add
      (((e ⟪h,y⟫).mul (e ⟪x,k⟫)).mul (slope_square ⟪h,k⟫))
  simpa only [one_mul, diff, ker] using hh.const_mul (exp ⟪x,y⟫)

theorem diff_algebra (t : ℝ) (ht : t ≠ 0) (x y h k : E) (a b : ℝ) :
    diff t x y h k a b =
      ((1/t)*exp ⟪x + t • h, y + t • k⟫ + (a - 1/t)*exp ⟪x,y + t • k⟫)*(1/t) +
      ((1/t)*exp ⟪x + t • h, y⟫ + (a - 1/t)*exp ⟪x,y⟫)*(b - 1/t) := by
  have e : ⟪x+t • h, y+t • k⟫ = ⟪x,y⟫+t*⟪h,y⟫+t*⟪x,k⟫+t^2*⟪h,k⟫ := by
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
    ring
  rw [e]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    exp_add, diff, slopeE]
  field_simp
  ring

theorem diff_psd (t : ℝ) (ht : t ≠ 0) (x h : ι → E) (a : ι → ℝ) :
    (Matrix.of (fun i j => diff t (x i) (x j) (h i) (h j) (a i) (a j))).PosSemidef := by
  classical
  let p (z : ι × Bool) := if z.2 then x z.1 + t • h z.1 else x z.1
  let D : Matrix (ι × Bool) ι ℝ := Matrix.of fun z j =>
    if z.1 = j then (if z.2 then 1/t else a j - 1/t) else 0
  let M := Matrix.of (fun i j => exp ⟪p i, p j⟫)
  have eq : Matrix.of (fun i j => diff t (x i) (x j) (h i) (h j) (a i) (a j)) =
      Dᴴ * M * D := by
    ext i j
    rw [Matrix.of_apply, diff_algebra t ht]
    simp [Matrix.mul_apply, Fintype.sum_prod_type, D, M, p,
      ite_mul, mul_ite]
  rw [eq]
  exact (exp_psd p).conjTranspose_mul_mul_same D

theorem ker_psd (x h : ι → E) (a : ι → ℝ) :
    (Matrix.of (fun i j => ker (x i) (x j) (h i) (h j) (a i) (a j))).PosSemidef := by
  let M (t : ℝ) := Matrix.of fun i j => diff t (x i) (x j) (h i) (h j) (a i) (a j)
  have hlim : Tendsto M (𝓝[≠] (0:ℝ)) (𝓝 (Matrix.of
      (fun i j => ker (x i) (x j) (h i) (h j) (a i) (a j)))) :=
    tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j =>
      diff_limit (x i) (x j) (h i) (h j) (a i) (a j)
  apply Matrix.posSemidef_is_closed.mem_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact diff_psd t (show t ≠ 0 from ht) x h a

def gauss (x y : E) := exp (-(‖x‖^2)/2 - (‖y‖^2)/2 + ⟪x,y⟫)

def pair (x y h k : E) (a b : ℝ) :=
  gauss x y * ((a + ⟪h,y⟫) * (b + ⟪x,k⟫) + ⟪h,k⟫)

/-- A single common real coordinate space realizes all mixed pairs on any finite set. -/
theorem realization (x h : ι → E) (a : ι → ℝ) :
    ∃ w : ι → ι → ℝ, ∀ i j, ∑ k, w i k * w j k =
      pair (x i) (x j) (h i) (h j) (a i) (a j) := by
  classical
  obtain ⟨A,hA⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (ker_psd x h a).nonneg
  refine ⟨fun i k => exp (-(‖x i‖^2)/2) * A k i, ?_⟩
  intro i j
  have hc := congrArg (fun M : Matrix ι ι ℝ => M i j) hA
  simp only [Matrix.star_eq_conjTranspose, Matrix.mul_apply, Matrix.conjTranspose_apply,
    star_trivial, Matrix.of_apply] at hc
  calc
    _ = exp (-(‖x i‖^2)/2) * exp (-(‖x j‖^2)/2) * ∑ k, A k i * A k j := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      ring
    _ = _ := by
      rw [← hc]
      unfold ker pair gauss
      rw [sub_eq_add_neg, ← neg_div, exp_add, exp_add]
      ring

theorem gauss_diag (x : E) : gauss x x = 1 := by
  unfold gauss
  rw [real_inner_self_eq_norm_sq]
  convert Real.exp_zero using 2
  ring

theorem readout (x y h : E) (a : ℝ) :
    pair x y h 0 a 1 = gauss x y * (a + ⟪h,y⟫) := by
  simp [pair]

theorem norm_sq (x h : E) (a : ℝ) :
    pair x x h h a a = (a + ⟪h,x⟫)^2 + ‖h‖^2 := by
  unfold pair
  rw [gauss_diag, one_mul, real_inner_self_eq_norm_sq, real_inner_comm x h]
  ring



theorem scaled_readout (x y h : E) (a r : ℝ) (hr : 0 < r) :
    pair (√r • x) (√r • y) ((√r)⁻¹ • h) 0 a 1 =
      exp (-(r/2) * (‖x‖^2 + ‖y‖^2 - 2 * ⟪x,y⟫)) * (a + ⟪h,y⟫) := by
  rw [readout, real_inner_smul_left, real_inner_smul_right,
    inv_mul_cancel_left₀ (Real.sqrt_ne_zero'.mpr hr)]
  unfold gauss
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg r),
    mul_pow, mul_pow, Real.sq_sqrt hr.le, real_inner_smul_left, real_inner_smul_right,
    ← mul_assoc (√r) (√r), ← pow_two, Real.sq_sqrt hr.le]
  congr 2
  ring

theorem scaled_norm (x h : E) (a r : ℝ) (hr : 0 < r) :
    pair (√r • x) (√r • x) ((√r)⁻¹ • h) ((√r)⁻¹ • h) a a =
      (a + ⟪h,x⟫)^2 + ‖h‖^2/r := by
  rw [norm_sq, real_inner_smul_left, real_inner_smul_right,
    inv_mul_cancel_left₀ (Real.sqrt_ne_zero'.mpr hr), norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
    mul_pow, inv_pow, Real.sq_sqrt hr.le, div_eq_mul_inv, mul_comm r⁻¹]

end Abilitesophi.Coherent
