
import Agreement
import LoadTransfer
import LoadBasis

/-!
# Independent entrances, with the actual self-adjoint flow

The two compressed columns determine the search-plane eigenmodes. The
full unitary is the exponential of the given block operator.
-/
noncomputable section
open Real Filter Asymptotics Topology NormedSpace
open scoped InnerProductSpace
namespace Thread.Load
open TwoLevel Tails
attribute [local instance] InnerProductSpace.complexToReal

variable {G : Type} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
  {n : ℕ} {m D Δ : ℕ → ℝ} {P : ℕ → ℝ → ℝ} {δ : ℝ}

theorem flow_commutes (H : G →L[ℂ] G) (ha : IsSelfAdjoint H) (t : ℝ) (z : G) :
    H (evolution H ha t z) = evolution H ha t (H z) :=
  DFunLike.congr_fun ((((Commute.refl H).smul_right (-Complex.I)).smul_right t).exp_right.eq) z

theorem flow_deriv (H : G →L[ℂ] G) (ha : IsSelfAdjoint H) (z : G) (t : ℝ) :
    HasDerivAt (fun s => evolution H ha s z) (-Complex.I • evolution H ha t (H z)) t := by
  rw [← flow_commutes]
  exact evolution_deriv H ha z t

theorem center_entries (hn : 2 ≤ n) {mu mw : ℝ}
    (hΔ : Δ n = (mw-mu) / ((n : ℝ) * √(n : ℝ))) :
    (n : ℝ)-2+mu/n = ((n : ℝ)-1+(mu+mw)/2/n) - √(n : ℝ) * bias Δ n ∧
    (n : ℝ)+mw/n = ((n : ℝ)-1+(mu+mw)/2/n) + √(n : ℝ) * bias Δ n := by
  have hp : 0 < n := by omega
  rw [bias, hΔ]
  constructor <;> field_simp <;> ring

/-- The prescribed normalized launch in the unmarked–marked plane. -/
def start {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (n : ℕ) (u w : E) :=
  (hopping n : ℂ) • u + ((1/√(n : ℝ) : ℝ) : ℂ) • w

theorem start_norm {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (hn : 2 ≤ n) {u w : E} (hu : ‖u‖ = 1) (hw : ‖w‖ = 1) (ho : ⟪w,u⟫_ℂ = 0) :
    ‖start n u w‖ = 1 := by
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hh : 0 ≤ 1-1/(n : ℝ) := sub_nonneg.mpr (div_le_self zero_le_one hn')
  have hv : ⟪(hopping n : ℂ) • u,((1/√(n : ℝ) : ℝ) : ℂ) • w⟫_ℂ = 0 := by
    rw [inner_smul_left,inner_smul_right,inner_eq_zero_symm.mp ho]
    simp
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [start,pow_two,norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ hv,
    norm_smul, norm_smul, hu, hw, mul_one, mul_one, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, ← pow_two,← pow_two,sq_abs,sq_abs,hopping,
    Real.sq_sqrt hh,div_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
  ring

/-- All input bounds are on the physical block or its two compressed columns. -/
inductive Block (m D Δ : ℕ → ℝ) (P : ℕ → ℝ → ℝ) (n : ℕ) : Prop where
  | mk {E K G : Type}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    (A : E →L[ℂ] E) (V : E →L[ℂ] K) (J : K →L[ℂ] K)
    (F : Submodule ℂ E) [F.HasOrthogonalProjection]
    (H : G →L[ℂ] G) (i : E →ₗᵢ[ℂ] G) (j : K →ₗᵢ[ℂ] G)
    (hold : IsSelfAdjoint H)
    (hH : ∀ u y, H (i u + j y) = i (A u + V.adjoint y) + j (V u + J y))
    (hA : ∀ u ∈ F, A u ∈ F) (hQ : ∀ u ∈ Fᗮ, A u = -u)
    (hm : ‖V‖^2 ≤ m n) (hD : ‖J‖ ≤ D n)
    (mu mw : ℝ) (hmu : 0 ≤ mu) (hmw : 0 ≤ mw) (hum : mu ≤ m n) (hwm : mw ≤ m n)
    (hΔ : Δ n = (mw-mu) / ((n : ℝ) * √(n : ℝ)))
    (u w : E) (hu : u ∈ F) (hw : w ∈ F) (nu : ‖u‖ = 1) (nw : ‖w‖ = 1)
    (ho : ⟪w,u⟫_ℂ = 0)
    (hcu : F.starProjection (A u + (n : ℂ)⁻¹ • V.adjoint (V u)) =
      (((n : ℝ)-2+mu/n : ℝ) : ℂ) • u + ((√(n : ℝ) * hopping n : ℝ) : ℂ) • w)
    (hcw : F.starProjection (A w + (n : ℂ)⁻¹ • V.adjoint (V w)) =
      ((√(n : ℝ) * hopping n : ℝ) : ℂ) • u + (((n : ℝ)+mw/n : ℝ) : ℂ) • w)
    (hP : ∀ t, P n t = ‖⟪i w,evolution H hold t (i (start n u w))⟫_ℂ‖^2)


theorem wave_distance {t T : ℝ} (ht : t ∈ Set.Icc 0 T) (n : ℕ)
    (Δ : ℕ → ℝ) (δ : ℝ) :
    |probability (hopping n) (bias Δ n) t - probability 1 (δ/2) t| ≤
    |envelope (hopping n) (bias Δ n) - envelope 1 (δ/2)| +
    2 * |omega (hopping n) (bias Δ n) - omega 1 (δ/2)| * T := by
  let a := omega (hopping n) (bias Δ n)
  let b := omega 1 (δ/2)
  let X := envelope (hopping n) (bias Δ n)
  let Y := envelope 1 (δ/2)
  have hl : |Y| ≤ 1 := by
    rw [abs_of_nonneg (by unfold Y envelope; positivity : 0 ≤ Y)]
    unfold Y
    rw [limiting_peak]
    exact div_le_self zero_le_one (le_add_of_nonneg_right (by positivity))
  have hf : |sin (a*t) + sin (b*t)| ≤ 2 := by
    apply (abs_add_le _ _).trans
    linarith [abs_sin_le_one (a*t),abs_sin_le_one (b*t)]
  have hg : |sin (a*t) - sin (b*t)| ≤ |a-b| * T := by
    apply (abs_sin_sub_sin_le _ _).trans
    rw [← sub_mul,abs_mul,abs_of_nonneg ht.1]
    exact mul_le_mul_of_nonneg_left ht.2 (abs_nonneg _)
  change |X*sin (a*t)^2 - Y*sin (b*t)^2| ≤ |X-Y| + 2*|a-b| * T
  rw [show X*sin (a*t)^2 - Y*sin (b*t)^2 =
    (X-Y)*sin (a*t)^2 + Y*(sin (a*t)^2 - sin (b*t)^2) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,sq_sub_sq,abs_mul,abs_of_nonneg (sq_nonneg (sin (a*t)))]
  apply add_le_add (mul_le_of_le_one_right (abs_nonneg _) (sin_sq_le_one _))
  apply (mul_le_of_le_one_left (by positivity) hl).trans
  rw [mul_assoc]
  exact mul_le_mul hf hg (abs_nonneg _) (by norm_num)

/-- The error goes to zero uniformly over each bounded scaled interval. -/
theorem uniform_windows (hm : m =O[atTop] (fun n => (n : ℝ) * √(n : ℝ)))
    (hD : D =o[atTop] (fun n => (n : ℝ))) (hΔ : Tendsto Δ atTop (𝓝 δ))
    (h : ∀ᶠ n in atTop, Realizes m D Δ P n) (T : ℝ) :
    TendstoUniformlyOn (fun n τ => P n (τ/√(n : ℝ))) (probability 1 (δ/2)) atTop
      (Set.Icc 0 T) := by
  obtain ⟨e,r,_,_,_,hdrift,hb⟩ := rates hm hD hΔ
  have h₀ := (probability_error_zero (hdrift T)).add
    (((envelope_limit hΔ).sub_const (envelope 1 (δ/2))).abs.add
      ((((omega_limit hΔ).sub_const (omega 1 (δ/2))).abs.const_mul 2).mul_const T))
  simp only [sub_self,abs_zero,mul_zero,zero_mul,add_zero] at h₀
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [h,hb,h₀.eventually_lt_const hε] with n hn hb' hne
  intro τ hτ
  rw [Real.dist_eq,abs_sub_comm]
  apply lt_of_le_of_lt _ hne
  apply (abs_sub_le _ (probability (hopping n) (bias Δ n) τ) _).trans
  exact add_le_add ((hn.comparison hb'.1 hb'.2).2 τ T hτ.1 hτ.2)
    (wave_distance hτ n Δ δ)


theorem Block.realizes (hb : Block m D Δ P n) (hn : 2 ≤ n) : Realizes m D Δ P n := by
  cases hb with
  | mk A V J F H i j hold hH hA hQ hm hD mu mw hmu hmw hum hwm hΔ u w hu hw nu nw ho
      hcu hcw hP =>
    let K := F.starProjection.comp (A + (n : ℂ)⁻¹ • V.adjoint.comp V)
    obtain ⟨ha,hb⟩ := center_entries hn hΔ
    rw [ha] at hcu
    rw [hb] at hcw
    obtain ⟨x,y,hx,hy,nx,ny,hsu,hsw,hex,hey⟩ :=
      eigenbasis (Δ := Δ) (c := (mu+mw)/2) hn F K hu hw nu nw ho hcu hcw
    refine Realizes.mk A V J F H (fun t => (evolution H hold t).toLinearIsometry) i j
      hold (evolution_zero H hold) (flow_deriv H hold) (flow_commutes H hold)
      hH hA hQ hm hD ((mu+mw)/2) (by positivity) (by linarith)
      x y u w (start n u w) hx hy nx ny nu nw (start_norm hn nu nw ho) ho rfl hsu hsw
      hex hey ?_ hP
    rw [hcu, inner_add_right, inner_smul_right, inner_smul_right, ho,
      inner_self_eq_norm_sq_to_K, nw]
    simp

theorem block_limits (hm : m =O[atTop] (fun n => (n : ℝ) * √(n : ℝ)))
    (hD : D =o[atTop] (fun n => (n : ℝ))) (hΔ : Tendsto Δ atTop (𝓝 δ))
    (h : ∀ᶠ n in atTop, Block m D Δ P n) :
    (∀ T, TendstoUniformlyOn (fun n τ => P n (τ/√(n : ℝ))) (probability 1 (δ/2))
      atTop (Set.Icc 0 T)) ∧
    Tendsto (best P) atTop (𝓝 (1/(1+δ^2/4))) := by
  have hr := (h.and (eventually_ge_atTop 2)).mono fun _ h₀ => h₀.1.realizes h₀.2
  exact ⟨uniform_windows hm hD hΔ hr,(independent_limits hm hD hΔ hr).2⟩

end Thread.Load
