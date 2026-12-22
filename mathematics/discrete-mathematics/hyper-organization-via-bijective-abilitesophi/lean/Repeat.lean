import Conversion

/-! Sequential reuse of one auxiliary register in an orthogonal sum of T blocks. -/
noncomputable section
namespace Abilitesophi.Conversion

open scoped InnerProductSpace
open Finset

variable {H V : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V]

theorem catalyst_sq (O : V ≃ₗᵢ[ℂ] V) (u v : V) :
    ‖before O u v‖ ^ 2 = (‖u‖ ^ 2 + ‖v‖ ^ 2) / 2 := by
  have h : ‖u - O v‖ = ‖O.symm u - v‖ := by
    rw [← O.symm.norm_map (u - O v), map_sub, O.symm_apply_apply]
  have p := parallelogram_law_with_norm ℂ (O.symm u) v
  rw [O.symm.norm_map] at p
  rw [WithLp.prod_norm_sq_eq_of_L2]
  change ‖(1/2 : ℂ) • (O.symm u + v)‖ ^ 2 + ‖(1/2 : ℂ) • (u - O v)‖ ^ 2 = _
  rw [norm_smul, norm_smul, h]
  norm_num
  linarith

def ask (O : V ≃ₗᵢ[ℂ] V) (c : Pair V) : Pair V :=
  pair (O c.ofLp.1) (O.symm c.ofLp.2)

def step (U : Joint H V ≃ₗᵢ[ℂ] Joint H V) (O : V ≃ₗᵢ[ℂ] V) (s : H) (c : Pair V) :=
  U (pair s (ask O c))

def aux (U : Joint H V ≃ₗᵢ[ℂ] Joint H V) (O : V ≃ₗᵢ[ℂ] V) (s : H) : ℕ → Pair V
  | 0 => 0
  | n+1 => (step U O s (aux U O s n)).ofLp.2

def out (U : Joint H V ≃ₗᵢ[ℂ] Joint H V) (O : V ≃ₗᵢ[ℂ] V) (s : H) (n : ℕ) : H :=
  (step U O s (aux U O s n)).ofLp.1

theorem ask_dist (O : V ≃ₗᵢ[ℂ] V) (c w : Pair V) :
    ‖ask O c - ask O w‖ ^ 2 = ‖c - w‖ ^ 2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
  change ‖O c.ofLp.1 - O w.ofLp.1‖ ^ 2 + ‖O.symm c.ofLp.2 - O.symm w.ofLp.2‖ ^ 2 =
         ‖c.ofLp.1 - w.ofLp.1‖ ^ 2 + ‖c.ofLp.2 - w.ofLp.2‖ ^ 2
  rw [← map_sub, ← map_sub, O.norm_map, O.symm.norm_map]

variable (U : Joint H V ≃ₗᵢ[ℂ] Joint H V) (O : V ≃ₗᵢ[ℂ] V) (s t : H) (w : Pair V)

theorem step_error (h : step U O s w = pair t w) (c : Pair V) :
    ‖(step U O s c).ofLp.1 - t‖ ^ 2 + ‖(step U O s c).ofLp.2 - w‖ ^ 2 = ‖c - w‖ ^ 2 := by
  have he : ‖step U O s c - pair t w‖ ^ 2 = ‖c - w‖ ^ 2 := by
    rw [← h, step, step, ← map_sub, U.norm_map, WithLp.prod_norm_sq_eq_of_L2]
    change ‖s - s‖ ^ 2 + ‖ask O c - ask O w‖ ^ 2 = _
    rw [ask_dist, sub_self, norm_zero]
    ring
  rw [WithLp.prod_norm_sq_eq_of_L2] at he
  exact he

theorem residual (h : step U O s w = pair t w) (T : ℕ) :
    (∑ j ∈ range T, ‖out U O s j - t‖ ^ 2) + ‖aux U O s T - w‖ ^ 2 = ‖w‖ ^ 2 := by
  induction T with
  | zero => simp [aux]
  | succ n ih =>
    rw [sum_range_succ, add_assoc, out, aux, step_error U O s t w h]
    exact ih

abbrev Bank (H V : Type) (T : ℕ) :=
  WithLp 2 (PiLp 2 (fun _ : Fin T => H) × Pair V)

def bank (T : ℕ) (f : ℕ → H) (c : Pair V) : Bank H V T :=
  pair (WithLp.toLp 2 (fun j : Fin T => f j.val)) c

omit [InnerProductSpace ℂ H] [InnerProductSpace ℂ V] in
theorem bank_dist (T : ℕ) (f g : ℕ → H) (c d : Pair V) :
    ‖bank T f c - bank T g d‖ ^ 2 = (∑ j ∈ range T, ‖f j - g j‖ ^ 2) + ‖c - d‖ ^ 2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, ← Fin.sum_univ_eq_sum_range]
  rfl

theorem bank_error (h : step U O s w = pair t w) (T : ℕ) :
    ‖bank T (out U O s) (aux U O s T) - bank T (fun _ => t) 0‖ ≤ 2 * ‖w‖ := by
  let a := bank T (out U O s) (aux U O s T)
  let b := bank T (fun _ => t) w
  let c := bank T (fun _ => t) (0 : Pair V)
  have hab : ‖a - b‖ = ‖w‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    exact (bank_dist T (out U O s) (fun _ => t) (aux U O s T) w).trans
      (residual U O s t w h T)
  have hbc : ‖b - c‖ = ‖w‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp [b, c, bank_dist]
  calc
    ‖a - c‖ ≤ ‖a - b‖ + ‖b - c‖ := by simpa only [dist_eq_norm] using dist_triangle a b c
    _ = 2 * ‖w‖ := by rw [hab, hbc, two_mul]

def normalized {T : ℕ} (x : Bank H V T) : Bank H V T :=
  ((Real.sqrt T : ℂ)⁻¹) • x

theorem error (h : step U O s w = pair t w) (T : ℕ) (D : ℝ)
    (hw : ‖w‖ ^ 2 ≤ D) :
    ‖normalized (bank T (out U O s) (aux U O s T)) -
      normalized (bank T (fun _ => t) (0 : Pair V))‖ ≤
      2 * Real.sqrt (D / T) := by
  rw [normalized, normalized, ← smul_sub, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_div (le_trans (sq_nonneg _) hw)]
  have hwn : ‖w‖ ≤ Real.sqrt D := Real.le_sqrt_of_sq_le hw
  have he := (bank_error U O s t w h T).trans (mul_le_mul_of_nonneg_left hwn (by norm_num))
  convert mul_le_mul_of_nonneg_left he (inv_nonneg.mpr (Real.sqrt_nonneg T)) using 1
  ring

theorem conserved (T : ℕ) :
    (∑ j ∈ range T, ‖out U O s j‖ ^ 2) + ‖aux U O s T‖ ^ 2 = T * ‖s‖ ^ 2 := by
  induction T with
  | zero => simp [aux]
  | succ n ih =>
    have he : ‖out U O s n‖ ^ 2 + ‖aux U O s (n+1)‖ ^ 2 = ‖s‖ ^ 2 + ‖aux U O s n‖ ^ 2 := by
      have h : ‖ask O (aux U O s n)‖ ^ 2 = ‖aux U O s n‖ ^ 2 := by
        have hz : ask O 0 = 0 := by simp [ask, pair]
        simpa only [hz, sub_zero] using ask_dist O (aux U O s n) 0
      have hh : ‖step U O s (aux U O s n)‖ ^ 2 = ‖s‖ ^ 2 + ‖aux U O s n‖ ^ 2 := by
        rw [step, U.norm_map, WithLp.prod_norm_sq_eq_of_L2]
        change ‖s‖ ^ 2 + ‖ask O (aux U O s n)‖ ^ 2 = _
        rw [h]
      rw [WithLp.prod_norm_sq_eq_of_L2] at hh
      exact hh
    rw [sum_range_succ, Nat.cast_succ]
    linarith

theorem bank_unit (T : ℕ) (hT : 0 < T) (hs : ‖s‖ = 1) :
    ‖normalized (bank T (out U O s) (aux U O s T))‖ = 1 := by
  have h : ‖bank T (out U O s) (aux U O s T)‖ ^ 2 = T := by
    rw [WithLp.prod_norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    have he := conserved U O s T
    rw [hs, one_pow, mul_one, ← Fin.sum_univ_eq_sum_range] at he
    exact he
  have hh := congrArg Real.sqrt h
  rw [Real.sqrt_sq (norm_nonneg _)] at hh
  rw [normalized, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), hh]
  exact inv_mul_cancel₀ (by positivity)

theorem sufficient_steps (D : ℝ) (hD : 0 ≤ D) (T : ℕ) (hT : 0 < T)
    (ht : 5000 * D ≤ T) : 2 * Real.sqrt (D / T) ≤ 3 / 100 := by
  have h1 : D / T ≤ (1 : ℝ) / 5000 :=
    (div_le_iff₀ (by positivity : (0 : ℝ) < T)).mpr (by linarith)
  have h2 := Real.sq_sqrt (show 0 ≤ D / T by positivity)
  nlinarith

theorem allocation (D : ℝ) (hD : 0 ≤ D) :
    ∃ T : ℕ, 0 < T ∧ (T : ℝ) < 5000 * D + 2 ∧ 2 * Real.sqrt (D / T) ≤ 3 / 100 := by
  refine ⟨⌈5000 * D⌉₊ + 1, Nat.succ_pos _, ?_, ?_⟩
  · rw [Nat.cast_add, Nat.cast_one]
    linarith [Nat.ceil_lt_add_one (show 0 ≤ 5000 * D by positivity)]
  · apply sufficient_steps D hD _ (Nat.succ_pos _)
    rw [Nat.cast_succ]
    linarith [Nat.le_ceil (5000 * D)]

theorem repeat_transduction {ι : Type} [Fintype ι] [FiniteDimensional ℂ H]
    [FiniteDimensional ℂ V]
    (s t : ι → H) (O : ι → V ≃ₗᵢ[ℂ] V) (u v : ι → V) (D : ℝ)
    (h : ∀ i j, ⟪s i,s j⟫_ℂ - ⟪t i,t j⟫_ℂ =
      ⟪u i,O i (v j) - O j (v j)⟫_ℂ)
    (budget : ∀ i, (‖u i‖ ^ 2 + ‖v i‖ ^ 2) / 2 ≤ D) :
    ∃ U : Joint H V ≃ₗᵢ[ℂ] Joint H V, ∀ i (T : ℕ), 0 < T →
      ‖normalized (bank T (out U (O i) (s i)) (aux U (O i) (s i) T)) -
        normalized (bank T (fun _ => t i) (0 : Pair V))‖ ≤
        2 * Real.sqrt (D / T) := by
  obtain ⟨U, hu⟩ := transduce s t O u v h
  refine ⟨U, fun i T _ => ?_⟩
  apply error U (O i) (s i) (t i) (before (O i) (u i) (v i))
  · unfold step ask
    rw [query, hu i]
  · rw [catalyst_sq]
    exact budget i


theorem convert_bounded {ι : Type} [Fintype ι] [FiniteDimensional ℂ H]
    [FiniteDimensional ℂ V]
    (s t : ι → H) (O : ι → V ≃ₗᵢ[ℂ] V) (u v : ι → V) (D : ℝ)
    (hD : 0 ≤ D) (hs : ∀ i, ‖s i‖ = 1)
    (h : ∀ i j, ⟪s i,s j⟫_ℂ - ⟪t i,t j⟫_ℂ =
      ⟪u i,O i (v j) - O j (v j)⟫_ℂ)
    (budget : ∀ i, (‖u i‖ ^ 2 + ‖v i‖ ^ 2) / 2 ≤ D) :
    ∃ (U : Joint H V ≃ₗᵢ[ℂ] Joint H V) (T : ℕ), 0 < T ∧ (T : ℝ) < 5000 * D + 2 ∧
    ∀ i, let y := normalized (bank T (out U (O i) (s i)) (aux U (O i) (s i) T))
         ‖y‖ = 1 ∧ ‖y - normalized (bank T (fun _ => t i) (0 : Pair V))‖ ≤ 3 / 100 := by
  obtain ⟨U, hu⟩ := repeat_transduction s t O u v D h budget
  obtain ⟨T, hT, hT', ha⟩ := allocation D hD
  exact ⟨U, T, hT, hT', fun i => ⟨bank_unit U (O i) (s i) T hT (hs i), (hu i T hT).trans ha⟩⟩

end Abilitesophi.Conversion
