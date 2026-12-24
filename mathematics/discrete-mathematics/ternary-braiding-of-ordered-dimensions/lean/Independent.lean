
import Compression

/-!
# Search on the complete graph with independent entrances

All vectors and operators below can vary with n. The column norms, their
orthogonality and the block action are the hypotheses at each order.
The measurement uses the uniform core launch and the marked core site.
-/
noncomputable section
open Real Filter Asymptotics Topology Finset
open scoped InnerProductSpace
namespace Thread.Load
open TwoLevel Tails Geometry

variable {n : ℕ} {m D Δ : ℕ → ℝ} {P : ℕ → ℝ → ℝ} {δ : ℝ}

theorem mean_bounds {E K : Type}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (hn : 2 ≤ n) (e : OrthonormalBasis (Fin n) ℂ E) (w : Fin n) (V : E →L[ℂ] K)
    {M : ℝ} (h : ∀ i, ‖V (e i)‖^2 ≤ M) :
    0 ≤ mu e w V ∧ mu e w V ≤ M := by
  have hp := Geometry.pos hn
  unfold mu
  constructor
  · exact div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) hp.le
  rw [div_le_iff₀ hp]
  apply (sum_le_sum (fun i (_ : i ∈ univ.erase w) => h i)).trans_eq
  rw [sum_const,card_erase_of_mem (mem_univ w),card_univ,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_one,mul_comm]

/-- A single complete graph and its exterior, with any number of
orthogonal contacts at each vertex and a common load bound m n. -/
inductive Independent (m D Δ : ℕ → ℝ) (P : ℕ → ℝ → ℝ) (n : ℕ) : Prop where
  | mk {E K G : Type}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    (e : OrthonormalBasis (Fin n) ℂ E) (w : Fin n)
    (V : E →L[ℂ] K) (J : K →L[ℂ] K) (H : G →L[ℂ] G)
    (i : E →ₗᵢ[ℂ] G) (j : K →ₗᵢ[ℂ] G) (hold : IsSelfAdjoint H)
    (hH : ∀ x y, H (i x + j y) = i (A e w x + V.adjoint y) + j (V x + J y))
    (hind : ∀ a b, a ≠ b → ⟪V (e a),V (e b)⟫_ℂ = 0)
    (hm : ∀ a, ‖V (e a)‖^2 ≤ m n) (hD : ‖J‖ ≤ D n)
    (hΔ : Δ n = (‖V (e w)‖^2 - mu e w V) / ((n : ℝ) * √(n : ℝ)))
    (hP : ∀ t, P n t = ‖⟪i (e w),evolution H hold t (i (Clique.uniform e))⟫_ℂ‖^2)

theorem Independent.block (h : Independent m D Δ P n) (hn : 2 ≤ n) : Block m D Δ P n := by
  cases h with
  | mk e w V J H i j hold hH hind hm0 hD hΔ hP =>
    obtain ⟨h₀,h₁⟩ := mean_bounds hn e w V hm0
    have hm' : 0 ≤ m n := h₀.trans h₁
    refine Block.mk (A e w) V J (F e w) H i j hold hH (Geometry.hA e w hn)
      (Geometry.hQ e w hn) (Geometry.hm e V hind hm0 hm') hD (mu e w V) (‖V (e w)‖^2)
      h₀ (sq_nonneg _) h₁ (hm0 w) hΔ (u e w) (e w) (hu e w) (hw e w) (nu e w hn)
      (nw e w) (ho e w) (hcu e w V hn hind) (hcw e w V hn hind) ?_
    rw [start_uniform e w hn]
    exact hP

/-- The full scaled transition law and the best return over all times. -/
theorem independent (hm : m =O[atTop] (fun n => (n : ℝ) * √(n : ℝ)))
    (hD : D =o[atTop] (fun n => (n : ℝ))) (hΔ : Tendsto Δ atTop (𝓝 δ))
    (h : ∀ᶠ n in atTop, Independent m D Δ P n) :
    (∀ T, TendstoUniformlyOn (fun n τ => P n (τ/√(n : ℝ))) (probability 1 (δ/2))
      atTop (Set.Icc 0 T)) ∧
    Tendsto (best P) atTop (𝓝 (1/(1+δ^2/4))) := by
  apply block_limits hm hD hΔ
  filter_upwards [h,eventually_ge_atTop 2] with n hn hn'
  exact hn.block hn'

theorem independent_critical (hm : m =O[atTop] (fun n => (n : ℝ) * √(n : ℝ)))
    (hD : D =o[atTop] (fun n => (n : ℝ))) (hΔ : Tendsto Δ atTop (𝓝 δ))
    (h : ∀ᶠ n in atTop, Independent m D Δ P n) (hδ : |δ| = 2 * √3) :
    Tendsto (fun n => P n ((π/2)/√(n : ℝ))) atTop (𝓝 0) ∧
    Tendsto (fun n => P n ((π/4)/√(n : ℝ))) atTop (𝓝 (1/4)) ∧
    Tendsto (best P) atTop (𝓝 (1/4)) := by
  obtain ⟨hw,hb⟩ := independent hm hD hΔ h
  obtain ⟨h₁,h₂,h₃⟩ := critical_readings hδ
  have t₁ := (hw (π/2)).tendsto_at (x := π/2) ⟨by positivity,le_rfl⟩
  have t₂ := (hw (π/4)).tendsto_at (x := π/4) ⟨by positivity,le_rfl⟩
  rw [h₁] at t₁
  rw [h₂] at t₂
  rw [← limiting_peak,h₃] at hb
  exact ⟨t₁,t₂,hb⟩

theorem independent_balanced (hm : m =O[atTop] (fun n => (n : ℝ) * √(n : ℝ)))
    (hD : D =o[atTop] (fun n => (n : ℝ))) (hΔ : Tendsto Δ atTop (𝓝 0))
    (h : ∀ᶠ n in atTop, Independent m D Δ P n) :
    Tendsto (fun n => P n ((π/2)/√(n : ℝ))) atTop (𝓝 1) ∧
    Tendsto (best P) atTop (𝓝 1) := by
  obtain ⟨hw,hb⟩ := independent hm hD hΔ h
  have t := (hw (π/2)).tendsto_at (x := π/2) ⟨by positivity,le_rfl⟩
  rw [balanced] at t
  exact ⟨t, by simpa using hb⟩

end Thread.Load
