
import LoadErrors

/-!
# Transfer from the two approximate modes to physical probabilities

The same pair gives the uniform upper bound at all physical times and
the phase approximation at every bounded scaled time.
-/
noncomputable section
open Real Filter Asymptotics Topology
open scoped InnerProductSpace
namespace Thread.Load
open TwoLevel Mode

variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    {H : G →L[ℂ] G} {n : ℕ} {Δ : ℕ → ℝ} {c e r : ℝ}
    {x y q p u w s : G}

def gain (Δ : ℕ → ℝ) (n : ℕ) := hopping n / omega (hopping n) (bias Δ n)

def launch (n : ℕ) := |hopping n - 1| + 1 / √(n : ℝ)

theorem launch_zero : Tendsto launch atTop (𝓝 0) := by
  have hi : Tendsto (fun n : ℕ => (√(n : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  unfold launch
  simpa [one_div] using (hopping_limit.sub_const 1).abs.add hi

theorem launch_error (hu : ‖u‖ = 1) (hw : ‖w‖ = 1)
    (hs : s = (hopping n : ℂ) • u + (((1/√(n : ℝ) : ℝ) : ℂ)) • w) :
    ‖s-u‖ ≤ launch n := by
  rw [hs, show (hopping n : ℂ) • u + (((1/√(n : ℝ) : ℝ) : ℂ)) • w - u =
      (((hopping n - 1 : ℝ) : ℂ)) • u + (((1/√(n : ℝ) : ℝ) : ℂ)) • w by
        rw [Complex.ofReal_sub,Complex.ofReal_one]; module]
  apply (norm_add_le _ _).trans
  rw [norm_smul, norm_smul, hu, hw, mul_one, mul_one, Complex.norm_real,
      Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (by positivity : 0 ≤ 1/√(n : ℝ))]
  exact le_rfl

theorem gain_le (hn : 2 ≤ n) (Δ : ℕ → ℝ) : gain Δ n ≤ 1 := by
  rw [gain, div_le_iff₀ (omega_pos (hopping_pos hn) _),one_mul]
  exact le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))

theorem proj_product (hn : 2 ≤ n) (Δ : ℕ → ℝ) (c : ℝ) {a b : ℂ}
    (hz : a+b = 0)
    (he : (energy Δ n c 1 : ℂ) * a + (energy Δ n c (-1) : ℂ) * b =
      ((√(n : ℝ) * hopping n : ℝ) : ℂ)) :
    a = ((gain Δ n / 2 : ℝ) : ℂ) ∧ b = -a := by
  have h₁ : 0 < n := by omega
  have h₂ := omega_pos (hopping_pos hn) (bias Δ n)
  have hd : ((2 * √(n : ℝ) * omega (hopping n) (bias Δ n) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by positivity)
  have hb : b = -a := by linear_combination hz
  refine ⟨?_,hb⟩
  apply mul_left_cancel₀ hd
  rw [← Complex.ofReal_mul,show 2 * √(n : ℝ) * omega (hopping n) (bias Δ n) *
      (gain Δ n/2) = √(n : ℝ) * hopping n by unfold gain; field_simp]
  rw [← he,hb]
  unfold energy
  push_cast
  ring

/-- The two eigendirections decompose the unmarked and marked vectors.
The off-diagonal entry determines the product of their overlaps. -/
structure Pair (n : ℕ) (Δ : ℕ → ℝ) (c : ℝ) (H : G →L[ℂ] G)
    (e r : ℝ) (x y q p u w s : G) : Prop where
  size : 2 ≤ n
  plus : Approx n H (energy Δ n c 1) e r x q
  minus : Approx n H (energy Δ n c (-1)) e r y p
  unitU : ‖u‖ = 1
  unitW : ‖w‖ = 1
  unitS : ‖s‖ = 1
  launch : ‖s-u‖ ≤ Load.launch n
  splitU : u = ⟪x,u⟫_ℂ • x + ⟪y,u⟫_ℂ • y
  splitW : w = ⟪x,w⟫_ℂ • x + ⟪y,w⟫_ℂ • y
  product : ⟪x,u⟫_ℂ * ⟪w,x⟫_ℂ = ((gain Δ n / 2 : ℝ) : ℂ)
  opposite : ⟪y,u⟫_ℂ * ⟪w,y⟫_ℂ = -(⟪x,u⟫_ℂ * ⟪w,x⟫_ℂ)

theorem coeff {z v : G} (hz : ‖z‖ = 1) (hv : ‖v‖ = 1) : ‖⟪z,v⟫_ℂ‖ ≤ 1 := by
  simpa [hz,hv] using norm_inner_le_norm (𝕜 := ℂ) z v

theorem split_projection (hn : 2 ≤ n) (K : G →L[ℂ] G)
    (ho : ⟪w,u⟫_ℂ = 0) (hu : u = ⟪x,u⟫_ℂ • x + ⟪y,u⟫_ℂ • y)
    (hx : K x = (energy Δ n c 1 : ℂ) • x)
    (hy : K y = (energy Δ n c (-1) : ℂ) • y)
    (hK : ⟪w,K u⟫_ℂ = ((√(n : ℝ) * hopping n : ℝ) : ℂ)) :
    ⟪x,u⟫_ℂ * ⟪w,x⟫_ℂ = ((gain Δ n / 2 : ℝ) : ℂ) ∧
    ⟪y,u⟫_ℂ * ⟪w,y⟫_ℂ = -(⟪x,u⟫_ℂ * ⟪w,x⟫_ℂ) := by
  apply proj_product hn Δ c
  · rw [hu,inner_add_right,inner_smul_right,inner_smul_right] at ho
    exact ho
  · rw [hu, map_add, map_smul, map_smul, hx, hy, inner_add_right] at hK
    simp only [inner_smul_right] at hK
    rw [← hK]
    ring

theorem phase_norm (hn : 2 ≤ n) (Δ : ℕ → ℝ) (c τ : ℝ) :
    ‖(rotate (energy Δ n c 1) (-(τ/√(n : ℝ))) -
      rotate (energy Δ n c (-1)) (-(τ/√(n : ℝ)))) *
      ((gain Δ n / 2 : ℝ) : ℂ)‖^2 =
      probability (hopping n) (bias Δ n) τ := by
  have hn' : 0 < n := by omega
  let a := omega (hopping n) (bias Δ n)
  let b := (n : ℝ) - 1 + c/n
  have split (σ : ℝ) : rotate (energy Δ n c σ) (-(τ/√(n : ℝ))) =
      rotate b (-(τ/√(n : ℝ))) * rotate (σ*a) (-τ) := by
    rw [rotate,rotate,rotate,← Complex.exp_add,← add_mul,← Complex.ofReal_add]
    congr 3
    change (b + σ * (√(n : ℝ) * a)) * -(τ / √(n : ℝ)) = _
    field_simp
    ring
  rw [split,split,one_mul,neg_one_mul,← mul_sub,phase_difference, norm_mul,norm_mul,
    rotate_norm, one_mul,norm_mul,norm_mul,norm_neg,Complex.norm_I,
    Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs]
  norm_num [mul_pow,sq_abs,probability,envelope,gain,a]
  ring


theorem prob_bound {a b ε : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1)
    (h : a ≤ b + ε) (he : 0 ≤ ε) : a^2 ≤ b^2 + 2 * ε := by
  by_cases hd : a ≤ b
  · exact (pow_le_pow_left₀ ha hd 2).trans (le_add_of_nonneg_right (by positivity))
  nlinarith [mul_nonneg (show 0 ≤ 2-(a+b) by linarith) (show 0 ≤ a-b by linarith)]

theorem prob_diff {a b : ℂ} {ε : ℝ} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1)
    (h : ‖a-b‖ ≤ ε) : |‖a‖^2 - ‖b‖^2| ≤ 2*ε := by
  rw [sq_sub_sq, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ‖a‖+‖b‖)]
  exact mul_le_mul (by linarith) ((abs_norm_sub_norm_le _ _).trans h) (abs_nonneg _)
    (by norm_num)

theorem norm_one_mul {a b : ℂ} {ε : ℝ} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ ε) :
    ‖a‖ * ‖b‖ ≤ ε := (mul_le_of_le_one_left (norm_nonneg _) ha).trans hb

variable (h : Pair n Δ c H e r x y q p u w s)
include h

theorem Pair.initial (U : G →ₗᵢ[ℂ] G) :
    ‖⟪w,U s⟫_ℂ - ⟪w,U u⟫_ℂ‖ ≤ Load.launch n := by
  rw [← inner_sub_right, ← map_sub]
  apply (norm_inner_le_norm _ _).trans
  rw [h.unitW,one_mul,U.norm_map]
  exact h.launch

theorem Pair.upper [CompleteSpace G] (hH : IsSelfAdjoint H)
    (U : G →ₗᵢ[ℂ] G) (hu : ∀ z, H (U z) = U (H z)) :
    ‖⟪w,U s⟫_ℂ‖^2 ≤ envelope (hopping n) (bias Δ n) +
      2*(Load.launch n + 2*cross e r) := by
  have hxy := h.plus.coupling h.minus (energy_gap h.size Δ c) hH U hu
  have hyx := h.minus.coupling h.plus (by rw [abs_sub_comm]; exact energy_gap h.size Δ c)
    hH U hu
  have hcr := (norm_nonneg _).trans hxy
  have hx := h.plus.unit
  have hy := h.minus.unit
  have h₁ := two_mode_bound U x y hx hy ⟪x,w⟫_ℂ ⟪y,w⟫_ℂ ⟪x,u⟫_ℂ ⟪y,u⟫_ℂ
    (cross e r) (cross e r) hxy hyx
  rw [← h.splitW, ← h.splitU] at h₁
  have h₂ := congrArg norm h.product
  have hg : 0 ≤ gain Δ n := div_nonneg (hopping_pos h.size).le (omega_pos (hopping_pos h.size) _).le
  have h₃ := congrArg norm h.opposite
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs, abs_of_nonneg (by positivity)] at h₂
  rw [norm_neg,norm_mul,norm_mul] at h₃
  have hc (z : G) : ‖⟪w,z⟫_ℂ‖ = ‖⟪z,w⟫_ℂ‖ := by
    rw [← inner_conj_symm,RCLike.norm_conj]
  rw [hc] at h₂
  rw [hc,hc x] at h₃
  have hd₁ := mul_le_of_le_one_left hcr
    (norm_one_mul (coeff hx h.unitW) (coeff hy h.unitU))
  have hd₂ := mul_le_of_le_one_left hcr
    (norm_one_mul (coeff hy h.unitW) (coeff hx h.unitU))
  change ‖⟪w,U s⟫_ℂ‖^2 ≤ gain Δ n ^ 2 + _
  apply prob_bound (norm_nonneg _) (coeff h.unitW ((U.norm_map _).trans h.unitS))
  · have h₄ := (norm_sub_norm_le _ _).trans (h.initial U)
    linarith
  · exact add_nonneg ((norm_nonneg _).trans h.launch) (by positivity)

theorem Pair.amplitude (U : G →ₗᵢ[ℂ] G) {a b : ℂ} {ε : ℝ}
    (ha : ‖U x - a • x‖ ≤ ε) (hb : ‖U y - b • y‖ ≤ ε) :
    ‖⟪w,U s⟫_ℂ - (a-b)*((gain Δ n / 2 : ℝ) : ℂ)‖ ≤ Load.launch n + 2*ε := by
  have h₁ : ‖⟪w,U x⟫_ℂ - a*⟪w,x⟫_ℂ‖ ≤ ε := by
    rw [← inner_smul_right,← inner_sub_right]
    apply (norm_inner_le_norm _ _).trans
    rwa [h.unitW,one_mul]
  have h₂ : ‖⟪w,U y⟫_ℂ - b*⟪w,y⟫_ℂ‖ ≤ ε := by
    rw [← inner_smul_right,← inner_sub_right]
    apply (norm_inner_le_norm _ _).trans
    rwa [h.unitW,one_mul]
  apply (norm_sub_le_norm_sub_add_norm_sub _ ⟪w,U u⟫_ℂ _).trans
  apply add_le_add (h.initial U)
  have hx := norm_one_mul (coeff h.plus.unit h.unitU) h₁
  have hy := norm_one_mul (coeff h.minus.unit h.unitU) h₂
  have h₃ : ⟪w,U u⟫_ℂ - (a-b)*((gain Δ n / 2 : ℝ) : ℂ) =
      ⟪x,u⟫_ℂ * (⟪w,U x⟫_ℂ - a*⟪w,x⟫_ℂ) +
      ⟪y,u⟫_ℂ * (⟪w,U y⟫_ℂ - b*⟪w,y⟫_ℂ) := by
    have he := congrArg (fun z => ⟪w,U z⟫_ℂ) h.splitU
    rw [map_add,map_smul,map_smul,inner_add_right,inner_smul_right,inner_smul_right] at he
    rw [he,← h.product]
    linear_combination b * h.opposite
  rw [h₃,two_mul]
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_mul]
  exact add_le_add hx hy

theorem Pair.fixed (U : ℝ → G →ₗᵢ[ℂ] G) (hu : ∀ z, U 0 z = z)
    (hd : ∀ z t, HasDerivAt (fun s => U s z) (-Complex.I • U t (H z)) t)
    {τ T : ℝ} (ht : 0 ≤ τ) (hT : τ ≤ T) :
    |‖⟪w,U (τ/√(n : ℝ)) s⟫_ℂ‖^2 - probability (hopping n) (bias Δ n) τ|
      ≤ 2*(Load.launch n + 2*drift e r T) := by
  have ht' := div_nonneg ht (sqrt_nonneg (n : ℝ))
  have hT' := div_le_div_of_nonneg_right hT (sqrt_nonneg (n : ℝ))
  have h₁ := h.amplitude _ (h.plus.evolve U hu hd ht' hT') (h.minus.evolve U hu hd ht' hT')
  rw [← phase_norm h.size Δ c]
  apply prob_diff (coeff h.unitW (((U _).norm_map _).trans h.unitS)) _ h₁
  apply le_of_sq_le_sq _ zero_le_one
  rw [phase_norm h.size, one_pow]
  apply (probability_le _ _ _).trans
  exact pow_le_one₀ (div_nonneg (hopping_pos h.size).le
    (omega_pos (hopping_pos h.size) _).le) (gain_le h.size Δ)


omit h
variable {m D : ℕ → ℝ} {P : ℕ → ℝ → ℝ} {δ : ℝ}

/-- The Hilbert spaces can be chosen separately at each n. These data
contain the block equations and the finite search-plane eigensystem.
There is no asymptotic comparison or probability bound in the input. -/
inductive Realizes (m D Δ : ℕ → ℝ) (P : ℕ → ℝ → ℝ) (n : ℕ) : Prop where
  | mk {E K G : Type}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    (A : E →L[ℂ] E) (V : E →L[ℂ] K) (J : K →L[ℂ] K)
    (F : Submodule ℂ E) [F.HasOrthogonalProjection]
    (H : G →L[ℂ] G) (U : ℝ → G →ₗᵢ[ℂ] G)
    (i : E →ₗᵢ[ℂ] G) (j : K →ₗᵢ[ℂ] G)
    (hold : IsSelfAdjoint H)
    (hu : ∀ z, U 0 z = z)
    (hd : ∀ z t, HasDerivAt (fun s => U s z) (-Complex.I • U t (H z)) t)
    (hcomm : ∀ t z, H (U t z) = U t (H z))
    (hH : ∀ u y, H (i u + j y) = i (A u + V.adjoint y) + j (V u + J y))
    (hA : ∀ u ∈ F, A u ∈ F) (hQ : ∀ u ∈ Fᗮ, A u = -u)
    (hm : ‖V‖^2 ≤ m n) (hD : ‖J‖ ≤ D n) (c : ℝ) (hc : 0 ≤ c) (hcm : c ≤ m n)
    (x y u w s : E) (hx : x ∈ F) (hy : y ∈ F)
    (nx : ‖x‖ = 1) (ny : ‖y‖ = 1) (nu : ‖u‖ = 1) (nw : ‖w‖ = 1) (ns : ‖s‖ = 1)
    (ho : ⟪w,u⟫_ℂ = 0)
    (hstart : s = (hopping n : ℂ) • u + ((1/√(n : ℝ) : ℝ) : ℂ) • w)
    (hsu : u = ⟪x,u⟫_ℂ • x + ⟪y,u⟫_ℂ • y)
    (hsw : w = ⟪x,w⟫_ℂ • x + ⟪y,w⟫_ℂ • y)
    (hex : F.starProjection (A x + (n : ℂ)⁻¹ • V.adjoint (V x)) =
      (energy Δ n c 1 : ℂ) • x)
    (hey : F.starProjection (A y + (n : ℂ)⁻¹ • V.adjoint (V y)) =
      (energy Δ n c (-1) : ℂ) • y)
    (hK : ⟪w,F.starProjection (A u + (n : ℂ)⁻¹ • V.adjoint (V u))⟫_ℂ =
      ((√(n : ℝ) * hopping n : ℝ) : ℂ))
    (hP : ∀ t, P n t = ‖⟪i w,U t (i s)⟫_ℂ‖^2)

theorem Realizes.comparison (h : Realizes m D Δ P n) (hn : 2 ≤ n)
    (hb : Budget m D Δ n e r) :
    (∀ t, P n t ≤ envelope (hopping n) (bias Δ n) + 2*(launch n + 2*cross e r)) ∧
    ∀ τ T, 0 ≤ τ → τ ≤ T →
      |P n (τ/√(n : ℝ)) - probability (hopping n) (bias Δ n) τ|
        ≤ 2*(launch n + 2*drift e r T) := by
  cases h with
  | mk A V J F H U i j hold hu hd hcomm hH hA hQ hm hD c hc hcm
      x y u w s hx hy nx ny nu nw ns ho hstart hsu hsw hex hey hK hP =>
    obtain ⟨q,hq⟩ := hb.mode A V J F hm hD hc hcm (s := 1) (by norm_num)
      i j hH hA hQ hx nx hex
    obtain ⟨p,hp⟩ := hb.mode A V J F hm hD hc hcm (s := -1) (by norm_num)
      i j hH hA hQ hy ny hey
    let K := F.starProjection.comp (A + (n : ℂ)⁻¹ • (V.adjoint.comp V))
    obtain ⟨h₁,h₂⟩ := split_projection (Δ := Δ) (c := c) hn K ho hsu hex hey hK
    have pair : Pair n Δ c H e r (i x) (i y) q p (i u) (i w) (i s) := by
      refine ⟨hn,hq,hp, by rwa [i.norm_map], by rwa [i.norm_map], by rwa [i.norm_map],
        ?_,?_,?_,?_,?_⟩
      · rw [← map_sub,i.norm_map]
        exact launch_error nu nw hstart
      · simp only [i.inner_map_map,← map_smul,← map_add]
        exact congrArg i hsu
      · simp only [i.inner_map_map,← map_smul,← map_add]
        exact congrArg i hsw
      · simpa only [i.inner_map_map] using h₁
      · simpa only [i.inner_map_map] using h₂
    constructor
    · intro t
      rw [hP]
      exact pair.upper hold (U t) (hcomm t)
    · intro τ T ht hT
      rw [hP]
      exact pair.fixed U hu hd ht hT

theorem probability_error_zero {f : ℕ → ℝ} (hf : Tendsto f atTop (𝓝 0)) :
    Tendsto (fun n => 2*(launch n + 2*f n)) atTop (𝓝 0) := by
  simpa using (launch_zero.add (hf.const_mul 2)).const_mul 2

/-- All compact scaled windows, including sequences of varying reading times,
and the best return over the entire positive physical time axis. -/
theorem independent_limits (hm : m =O[atTop] (fun n => (n : ℝ) * √(n : ℝ)))
    (hD : D =o[atTop] (fun n => (n : ℝ))) (hΔ : Tendsto Δ atTop (𝓝 δ))
    (h : ∀ᶠ n in atTop, Realizes m D Δ P n) :
    (∀ t : ℕ → ℝ, ∀ τ : ℝ, Tendsto t atTop (𝓝 τ) → (∀ᶠ n in atTop, 0 ≤ t n) →
      Tendsto (fun n => P n (t n/√(n : ℝ))) atTop (𝓝 (probability 1 (δ/2) τ))) ∧
    Tendsto (best P) atTop (𝓝 (1/(1+δ^2/4))) := by
  obtain ⟨e,r,_,_,hcross,hdrift,hb⟩ := rates hm hD hΔ
  have hc := (h.and hb).mono fun n h₀ => h₀.1.comparison h₀.2.1 h₀.2.2
  have herr (t : ℕ → ℝ) (T : ℝ) (ht : ∀ᶠ n in atTop, 0 ≤ t n ∧ t n ≤ T) :
      Tendsto (fun n => P n (t n/√(n : ℝ)) - probability (hopping n) (bias Δ n) (t n))
        atTop (𝓝 0) := by
    apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (probability_error_zero (hdrift T)) (Eventually.of_forall fun _ => abs_nonneg _)
    filter_upwards [hc,ht] with n h₀ ht'
    exact h₀.2 (t n) T ht'.1 ht'.2
  constructor
  · intro t τ ht hn
    apply transfer_limit hΔ ht P
    apply herr t (τ+1)
    exact hn.and ((ht.eventually_lt_const (by linarith : τ < τ+1)).mono fun _ h₀ => h₀.le)
  apply all_time_limit hΔ P (probability_error_zero hcross)
  · exact hc.mono fun _ h₀ t _ => h₀.1 t
  · exact fun τ ht => herr (fun _ => τ) τ (Eventually.of_forall fun _ => ⟨ht,le_rfl⟩)

end Thread.Load
