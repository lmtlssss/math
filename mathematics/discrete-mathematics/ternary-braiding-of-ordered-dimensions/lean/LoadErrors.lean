import ModeLift
import TwoLevel

/-!
# Vanishing errors for the two lifted modes

A scalar estimate is uniform in all Hilbert spaces and operators at a
given order n. This permits the core and exterior to change with n.
The squared coupling norm is bounded by the largest entrance load.
-/
noncomputable section
open Real Filter Asymptotics Topology
open scoped InnerProductSpace
namespace Thread.Load

/-- The two small quantities bounding ‖V‖/n and (|n−λ| + ‖D‖)/n. -/
def ratio (C : ℝ) (n : ℕ) : ℝ := √(C / √(n : ℝ))
def detuning (B : ℝ) (D : ℕ → ℝ) (n : ℕ) : ℝ := B / √(n : ℝ) + D n / n

def shift (L : ℝ) : ℝ := 2 * L + 4 * L^2
def defect (C L R : ℝ) : ℝ := 2 * C * (R + 2 * L)
def cross (e r : ℝ) : ℝ := e + (1+e)*e + (r*(1+e)+(1+e)*r)
def drift (e r T : ℝ) : ℝ := 2*e + T*r

theorem ratio_zero (C : ℝ) : Tendsto (ratio C) atTop (𝓝 0) := by
  have hi : Tendsto (fun n : ℕ => (√(n : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  unfold ratio
  simpa [div_eq_mul_inv] using (hi.const_mul C).sqrt

theorem detuning_zero (B : ℝ) {D : ℕ → ℝ}
    (hD : D =o[atTop] (fun n => (n : ℝ))) :
    Tendsto (detuning B D) atTop (𝓝 0) := by
  have hi : Tendsto (fun n : ℕ => (√(n : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  unfold detuning
  simpa [div_eq_mul_inv] using (hi.const_mul B).add hD.tendsto_div_nhds_zero

theorem shift_zero {L : ℕ → ℝ} (hL : Tendsto L atTop (𝓝 0)) :
    Tendsto (fun n => shift (L n)) atTop (𝓝 0) := by
  simpa [shift] using (hL.const_mul 2).add ((hL.pow 2).const_mul 4)

theorem defect_zero (C : ℝ) {L R : ℕ → ℝ}
    (hL : Tendsto L atTop (𝓝 0)) (hR : Tendsto R atTop (𝓝 0)) :
    Tendsto (fun n => defect C (L n) (R n)) atTop (𝓝 0) := by
  simpa [defect] using (hR.add (hL.const_mul 2)).const_mul (2*C)

theorem cross_zero {e r : ℕ → ℝ} (he : Tendsto e atTop (𝓝 0))
    (hr : Tendsto r atTop (𝓝 0)) :
    Tendsto (fun n => cross (e n) (r n)) atTop (𝓝 0) := by
  have h := he.const_add 1
  simpa [cross] using (he.add (h.mul he)).add ((hr.mul h).add (h.mul hr))

theorem drift_zero (T : ℝ) {e r : ℕ → ℝ} (he : Tendsto e atTop (𝓝 0))
    (hr : Tendsto r atTop (𝓝 0)) :
    Tendsto (fun n => drift (e n) (r n) T) atTop (𝓝 0) := by
  simpa [drift] using (he.const_mul 2).add (hr.const_mul T)

variable {n : ℕ} {C L R : ℝ}

/-- A single size condition covers either choice of the effective eigenvalue. -/
structure Bounds (n : ℕ) (C L R M D a : ℝ) : Prop where
  pos : 0 < n
  ratio : M / n ≤ L
  load : M^2 ≤ C * n * √(n : ℝ)
  far : |(n : ℝ) - a| + D ≤ n * R
  small : R ≤ 1 / 2

theorem bounds_of_load {B M d a : ℝ} {D : ℕ → ℝ} (hn : 0 < n)
    (hM : M^2 ≤ C * ((n : ℝ) * √(n : ℝ))) (hd : d ≤ D n)
    (ha : |(n : ℝ) - a| ≤ B * √(n : ℝ))
    (hR : detuning B D n ≤ 1 / 2) :
    Bounds n C (ratio C n) (detuning B D n) M d a := by
  have hp : 0 < (n : ℝ) := by positivity
  have hs := Real.sq_sqrt hp.le
  refine ⟨hn, ?_, by rwa [mul_assoc], ?_, hR⟩
  · apply Real.le_sqrt_of_sq_le
    rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    calc
      _ ≤ C * ((n : ℝ) * √(n : ℝ)) * √(n : ℝ) :=
        mul_le_mul_of_nonneg_right hM (sqrt_nonneg _)
      _ = _ := by rw [mul_assoc, mul_assoc, ← pow_two, hs]; ring
  · apply (add_le_add ha hd).trans
    apply le_of_eq
    unfold detuning
    rw [mul_add, mul_div_cancel₀ _ hp.ne', ← mul_div_assoc]
    congr 1
    rw [eq_div_iff (by positivity), mul_assoc, ← pow_two, hs, mul_comm]

theorem eventually_bounds {m D b : ℕ → ℝ}
    (hm : m =O[atTop] (fun n => (n : ℝ) * √(n : ℝ)))
    (hD : D =o[atTop] (fun n => (n : ℝ)))
    (hb : b =O[atTop] (fun n => √(n : ℝ))) :
    ∃ C B : ℝ, ∀ᶠ n in atTop, ∀ M d a : ℝ,
      M^2 ≤ m n → d ≤ D n → |(n : ℝ)-a| ≤ b n →
      Bounds n C (ratio C n) (detuning B D n) M d a := by
  obtain ⟨C,_,hM⟩ := hm.exists_pos
  obtain ⟨B,_,hB⟩ := hb.exists_pos
  refine ⟨C,B,?_⟩
  filter_upwards [eventually_gt_atTop 0, hM.bound, hB.bound,
    (detuning_zero B hD).eventually_lt_const (by norm_num : (0 : ℝ) < 1/2)]
    with n hn h₁ h₂ h₃
  simp only [Real.norm_eq_abs,abs_of_nonneg (sqrt_nonneg _),
    abs_of_nonneg (show 0 ≤ (n : ℝ) * √(n : ℝ) by positivity)] at h₁ h₂
  intro M d a hM hd ha
  exact bounds_of_load hn (hM.trans ((le_abs_self _).trans h₁)) hd
    (ha.trans ((le_abs_self _).trans h₂)) h₃.le


variable {M d a : ℝ}

theorem Bounds.distance (h : Bounds n C L R M d a) (hd : 0 ≤ d) :
    (n : ℝ)/2 ≤ |a|-d ∧ (n : ℝ)/2 ≤ |a+1| := by
  have hb := h.far.trans (mul_le_mul_of_nonneg_left h.small (Nat.cast_nonneg _))
  constructor <;> linarith [le_abs_self ((n : ℝ)-a),le_abs_self a,le_abs_self (a+1)]

theorem Bounds.scalars (h : Bounds n C L R M d a) (hd : 0 ≤ d) (hm : 0 ≤ M)
    {y : ℝ} (hy : 0 ≤ y) (hey : y ≤ M / (|a| - d)) :
    y + M * y / |a + 1| ≤ shift L ∧
    M * (((|(n : ℝ)-a| + d) * y / n) + M * y / |a + 1|) ≤ defect C L R * √(n : ℝ) := by
  have hp : 0 < (n : ℝ) := by exact_mod_cast h.pos
  obtain ⟨h₁,h₂⟩ := h.distance hd
  have hL : 0 ≤ L := (div_nonneg hm hp.le).trans h.ratio
  have hR : 0 ≤ R := nonneg_of_mul_nonneg_right
    ((add_nonneg (abs_nonneg _) hd).trans h.far) hp
  have h₃ : y ≤ 2 * (M / n) :=
    (hey.trans (div_le_div_of_nonneg_left hm (by positivity) h₁)).trans_eq (by ring)
  have h₄ := h₃.trans (mul_le_mul_of_nonneg_left h.ratio (by norm_num))
  have h₅ : M*y / |a+1| ≤ 2 * L * y := by
    apply (div_le_div_of_nonneg_left (mul_nonneg hm hy) (by positivity) h₂).trans
    rw [show M*y / ((n : ℝ)/2) = 2 * (M / n) * y by ring]
    gcongr
    exact h.ratio
  constructor
  · apply (add_le_add h₄ (h₅.trans (mul_le_mul_of_nonneg_left h₄
      (mul_nonneg (by norm_num) hL)))).trans_eq
    unfold shift
    ring
  have h₆ : (|(n : ℝ)-a| + d) * y / n ≤ R * y := by
    rw [div_le_iff₀ hp]
    exact (mul_le_mul_of_nonneg_right h.far hy).trans_eq (by ring)
  have h₇ : M * y ≤ 2*C*√(n : ℝ) := by
    apply (mul_le_mul_of_nonneg_left h₃ hm).trans
    rw [show M * (2 * (M / n)) = (2*M^2)/n by ring, div_le_iff₀ hp]
    linarith only [h.load]
  apply (mul_le_mul_of_nonneg_left (add_le_add h₆ h₅) hm).trans
  rw [← add_mul, ← mul_assoc, mul_right_comm]
  exact (mul_le_mul_of_nonneg_right h₇ (by positivity : 0 ≤ R + 2*L)).trans_eq
    (by unfold defect; ring)


open Mode ModeLift
variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    {H : G →L[ℂ] G} {e r : ℝ} {x w q p : G}

/-- A mode close to a unit vector with a residual small on the √n scale. -/
structure Approx (n : ℕ) (H : G →L[ℂ] G) (a e r : ℝ) (x q : G) : Prop where
  pos : 0 < n
  unit : ‖x‖ = 1
  distance : ‖x-q‖ ≤ e
  error : ‖residual H a q‖ ≤ r * √(n : ℝ)

section Lifting
variable {E K : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (A : E →L[ℂ] E) (V : E →L[ℂ] K) (D : K →L[ℂ] K)
    (P : Submodule ℂ E) [P.HasOrthogonalProjection]

/-- Use actual Hilbert embeddings of both summands. The estimates use only
their isometry property and the block action of the full Hamiltonian. -/
theorem lift (i : E →ₗᵢ[ℂ] G) (j : K →ₗᵢ[ℂ] G)
    (hH : ∀ u y, H (i u + j y) = i (A u + V.adjoint y) + j (V u + D y))
    (hA : ∀ u ∈ P, A u ∈ P) (hQ : ∀ u ∈ Pᗮ, A u = -u)
    {v : E} (hv : v ∈ P) (hn : ‖v‖ = 1)
    (heig : P.starProjection (A v + (n : ℂ)⁻¹ • V.adjoint (V v)) = (a : ℂ) • v)
    (h : Bounds n C L R ‖V‖ ‖D‖ a) :
    ∃ q, Approx n H a (shift L) (defect C L R) (i v) q := by
  have hp : 0 < (n : ℝ) := by exact_mod_cast h.pos
  obtain ⟨hd,ha⟩ := h.distance (norm_nonneg D)
  have hD : ‖D‖ < ‖(a : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    linarith
  have hne : (a : ℂ) + 1 ≠ 0 := by
    apply norm_pos_iff.mp
    rw [← Complex.ofReal_one, ← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs]
    linarith
  obtain ⟨y,hy⟩ := exterior_exists D hD (V v)
  let z := correction V P (a : ℂ) y
  have h₁ := exterior_bound V D hD hy
  have h₂ := correction_bound V P (a : ℂ) y
  have h₃ := residual_bound A V D P h.pos hA hQ hv hne heig hy
  dsimp only at h₃
  rw [hn, mul_one, Complex.norm_real, Real.norm_eq_abs] at h₁
  have hn₁ : ‖(a : ℂ) + 1‖ = |a + 1| := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs]
  have hn₂ : ‖(n : ℂ) - (a : ℂ)‖ = |(n : ℝ) - a| := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  rw [hn₁] at h₂
  rw [hn₁, hn₂] at h₃
  obtain ⟨h₄,h₅⟩ := h.scalars (norm_nonneg D) (norm_nonneg V) (norm_nonneg y) h₁
  refine ⟨i (v+z) + j y,h.pos, by rwa [i.norm_map], ?_,?_⟩
  · rw [norm_sub_rev, show i (v+z) + j y - i v = j y + i z by rw [map_add]; abel]
    apply (norm_add_le _ _).trans
    rw [j.norm_map, i.norm_map]
    exact (add_le_add le_rfl h₂).trans h₄
  · have he : residual H a (i (v+z) + j y) =
        i (A (v+z) + V.adjoint y - (a : ℂ) • (v+z)) +
        j (V (v+z) + D y - (a : ℂ) • y) := by
      rw [Mode.residual, hH, map_sub, map_sub, map_smul, map_smul, smul_add]
      abel
    rw [he]
    apply (norm_add_le _ _).trans
    rw [j.norm_map, i.norm_map]
    exact h₃.trans h₅

end Lifting

theorem Approx.norm_bound (hx : Approx n H a e r x q) : ‖q‖ ≤ 1+e := by
  have h := norm_sub_norm_le q x
  rw [hx.unit, norm_sub_rev] at h
  linarith [hx.distance]

theorem Approx.evolve (hx : Approx n H a e r x q) (U : ℝ → G →ₗᵢ[ℂ] G)
    (hu : ∀ z, U 0 z = z)
    (hd : ∀ z t, HasDerivAt (fun s => U s z) (-Complex.I • U t (H z)) t)
    {t T : ℝ} (ht : 0 ≤ t) (htT : t ≤ T / √(n : ℝ)) :
    ‖U t x - rotate a (-t) • x‖ ≤ drift e r T := by
  have hn : 0 < n := hx.pos
  have hs : 0 < √(n : ℝ) := by positivity
  apply (lifted_evolution H U hu hd a x q ht).trans
  apply add_le_add (mul_le_mul_of_nonneg_left hx.distance (by norm_num))
  apply (mul_le_mul htT hx.error (norm_nonneg _) (ht.trans htT)).trans_eq
  field_simp

theorem Approx.coupling [CompleteSpace G] {b : ℝ} (hx : Approx n H a e r x q)
    (hw : Approx n H b e r w p) (hab : √(n : ℝ) ≤ |a-b|)
    (hH : IsSelfAdjoint H) (U : G →ₗᵢ[ℂ] G) (hu : ∀ z, H (U z) = U (H z)) :
    ‖⟪x,U w⟫_ℂ‖ ≤ cross e r := by
  have hn : 0 < n := hx.pos
  have hs : 0 < √(n : ℝ) := by positivity
  have ha := sub_ne_zero.mp (abs_pos.mp (hs.trans_le hab))
  have he := (norm_nonneg _).trans hx.norm_bound
  have hr := (norm_nonneg _).trans hx.error
  apply (lifted_gap H hH U hu ha x w q p).trans
  rw [hw.unit, mul_one]
  apply add_le_add (add_le_add hx.distance
    (mul_le_mul hx.norm_bound hw.distance (norm_nonneg _) he))
  apply (div_le_div_of_nonneg_left (by positivity) hs hab).trans
  rw [div_le_iff₀ hs]
  exact (add_le_add (mul_le_mul hx.error hw.norm_bound (norm_nonneg _) hr)
    (mul_le_mul hx.norm_bound hw.error (norm_nonneg _) he)).trans_eq (by ring)


open TwoLevel

/-- The common load c is (m_w + mean)/2. The signs are +1 and -1. -/
def energy (Δ : ℕ → ℝ) (n : ℕ) (c s : ℝ) : ℝ :=
  (n : ℝ) - 1 + c/n + s * (√(n : ℝ) * omega (hopping n) (bias Δ n))

def radius (m Δ : ℕ → ℝ) (n : ℕ) : ℝ :=
  1 + |m n| / n + √(n : ℝ) * omega (hopping n) (bias Δ n)

variable {m Δ D : ℕ → ℝ} {δ : ℝ}

theorem energy_le {c s : ℝ} (hc : 0 ≤ c) (hcm : c ≤ m n)
    (hs : |s| = 1) :
    |(n : ℝ) - energy Δ n c s| ≤ radius m Δ n := by
  have he : (n : ℝ) - energy Δ n c s = (1 - c/n) -
      s * (√(n : ℝ) * omega (hopping n) (bias Δ n)) := by unfold energy; ring
  rw [he, radius]
  apply (abs_sub _ _).trans
  apply add_le_add
  · apply (abs_sub _ _).trans
    rw [abs_one, abs_of_nonneg (div_nonneg hc (Nat.cast_nonneg _))]
    exact add_le_add le_rfl (div_le_div_of_nonneg_right
      (hcm.trans (le_abs_self _)) (Nat.cast_nonneg _))
  · rw [abs_mul, hs, one_mul, abs_of_nonneg (by unfold omega; positivity)]

theorem energy_gap (hn : 2 ≤ n) (Δ : ℕ → ℝ) (c : ℝ) :
    √(n : ℝ) ≤ |energy Δ n c 1 - energy Δ n c (-1)| := by
  have hn' : 2 ≤ (n : ℝ) := by exact_mod_cast hn
  have hi : 1 / (n : ℝ) ≤ 1/2 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hn'
  have hs : 1/2 ≤ omega (hopping n) (bias Δ n) := by
    apply Real.le_sqrt_of_sq_le
    rw [hopping,Real.sq_sqrt (by linarith : 0 ≤ 1 - 1/(n : ℝ))]
    linarith [sq_nonneg (bias Δ n)]
  apply le_trans _ (le_abs_self _)
  unfold energy
  linarith [mul_le_mul_of_nonneg_left hs (sqrt_nonneg (n : ℝ))]

theorem radius_bigO (hm : m =O[atTop] (fun n => (n : ℝ) * √(n : ℝ)))
    (hΔ : Tendsto Δ atTop (𝓝 δ)) :
    radius m Δ =O[atTop] (fun n => √(n : ℝ)) := by
  obtain ⟨C,_,hC⟩ := hm.exists_pos
  let W := omega 1 (δ/2) + 1
  apply IsBigO.of_bound (1+C+W)
  filter_upwards [eventually_ge_atTop 1, hC.bound,
    (omega_limit hΔ).eventually_lt_const (by unfold W; linarith : omega 1 (δ/2) < W)]
    with n hn hc ho
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hp : 0 < (n : ℝ) := by linarith
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ (n : ℝ) * √(n : ℝ))] at hc
  have hb : |m n| / n ≤ C * √(n : ℝ) := by
    rw [div_le_iff₀ hp]
    exact hc.trans_eq (by ring)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, radius, abs_of_nonneg (by unfold omega; positivity),
    abs_of_nonneg (sqrt_nonneg _)]
  linarith [Real.one_le_sqrt.mpr hn',mul_le_mul_of_nonneg_left ho.le (sqrt_nonneg (n : ℝ))]

/-- Scalars before choosing either sign or either Hilbert space. -/
def Budget (m D Δ : ℕ → ℝ) (n : ℕ) (e r : ℝ) : Prop :=
  ∃ C L R : ℝ, e = shift L ∧ r = defect C L R ∧
    ∀ M d a : ℝ, M^2 ≤ m n → d ≤ D n → |(n : ℝ)-a| ≤ radius m Δ n →
      Bounds n C L R M d a

theorem rates (hm : m =O[atTop] (fun n => (n : ℝ) * √(n : ℝ)))
    (hD : D =o[atTop] (fun n => (n : ℝ))) (hΔ : Tendsto Δ atTop (𝓝 δ)) :
    ∃ e r : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧ Tendsto r atTop (𝓝 0) ∧
      Tendsto (fun n => cross (e n) (r n)) atTop (𝓝 0) ∧
      (∀ T, Tendsto (fun n => drift (e n) (r n) T) atTop (𝓝 0)) ∧
      ∀ᶠ n in atTop, 2 ≤ n ∧ Budget m D Δ n (e n) (r n) := by
  obtain ⟨C,B,h⟩ := eventually_bounds hm hD (radius_bigO hm hΔ)
  have he := shift_zero (ratio_zero C)
  have hr := defect_zero C (ratio_zero C) (detuning_zero B hD)
  refine ⟨_,_,he,hr,cross_zero he hr,fun T => drift_zero T he hr,?_⟩
  filter_upwards [eventually_ge_atTop 2,h] with n hn hb
  exact ⟨hn,C,ratio C n,detuning B D n,rfl,rfl,hb⟩

section Both
variable {E K : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (A : E →L[ℂ] E) (V : E →L[ℂ] K) (J : K →L[ℂ] K)
    (P : Submodule ℂ E) [P.HasOrthogonalProjection]

theorem Budget.mode (h : Budget m D Δ n e r) (hm : ‖V‖^2 ≤ m n)
    (hD : ‖J‖ ≤ D n) {c s : ℝ} (hc : 0 ≤ c) (hcm : c ≤ m n) (hs : |s| = 1)
    (i : E →ₗᵢ[ℂ] G) (j : K →ₗᵢ[ℂ] G)
    (hH : ∀ u y, H (i u + j y) = i (A u + V.adjoint y) + j (V u + J y))
    (hA : ∀ u ∈ P, A u ∈ P) (hQ : ∀ u ∈ Pᗮ, A u = -u)
    {v : E} (hv : v ∈ P) (hu : ‖v‖ = 1)
    (heig : P.starProjection (A v + (n : ℂ)⁻¹ • V.adjoint (V v)) =
      (energy Δ n c s : ℂ) • v) :
    ∃ q, Approx n H (energy Δ n c s) e r (i v) q := by
  obtain ⟨C,L,R,rfl,rfl,hb⟩ := h
  exact lift A V J P i j hH hA hQ hv hu heig
    (hb _ _ _ hm hD (energy_le hc hcm hs))

end Both

end Thread.Load
