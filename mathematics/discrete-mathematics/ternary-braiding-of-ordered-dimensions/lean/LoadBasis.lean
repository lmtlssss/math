import LoadErrors

/-! Explicit real rotation of the marked and unmarked plane. The
off-diagonal entry is positive at each order n ≥ 2. -/
noncomputable section
open Real
open scoped InnerProductSpace
namespace Thread.Load
open TwoLevel

theorem rotation_coefficients {h : ℝ} (hh : 0 < h) (d : ℝ) :
    ∃ a b : ℝ, a^2 + b^2 = 1 ∧
      -d * a + h * b = omega h d * a ∧ h * a + d * b = omega h d * b := by
  let r := omega h d + d
  let q := √(h^2 + r^2)
  have hq : 0 < q := by unfold q; positivity
  have hsq : q^2 = h^2 + r^2 := Real.sq_sqrt (by positivity)
  refine ⟨h / q,r / q,?_,?_,?_⟩
  · rw [div_pow,div_pow,← add_div,← hsq,div_self (by positivity)]
  · field_simp
    unfold r
    ring
  · field_simp
    unfold r
    linear_combination -(omega_sq h d)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {n : ℕ} {Δ : ℕ → ℝ} {c : ℝ} {u w : E}

theorem rotation_unit (nu : ‖u‖ = 1) (nw : ‖w‖ = 1) (ho : ⟪w,u⟫_ℂ = 0)
    {a b : ℝ} (hn : a^2 + b^2 = 1) :
    ‖(a : ℂ) • u + (b : ℂ) • w‖ = 1 := by
  have hi : ⟪u,w⟫_ℂ = 0 := inner_eq_zero_symm.mp ho
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ)]
  simp only [inner_add_left,inner_add_right,inner_smul_left,inner_smul_right,ho,hi]
  simp [inner_self_eq_norm_sq_to_K,nu,nw,Complex.mul_re]
  simpa only [pow_two] using hn

theorem rotation_split (nu : ‖u‖ = 1) (nw : ‖w‖ = 1) (ho : ⟪w,u⟫_ℂ = 0)
    {a b : ℝ} (hn : a^2 + b^2 = 1)
    (x y : E) (hx : x = (a : ℂ) • u + (b : ℂ) • w)
    (hy : y = -(b : ℂ) • u + (a : ℂ) • w) :
    u = ⟪x,u⟫_ℂ • x + ⟪y,u⟫_ℂ • y ∧ w = ⟪x,w⟫_ℂ • x + ⟪y,w⟫_ℂ • y := by
  have hi : ⟪u,w⟫_ℂ = 0 := inner_eq_zero_symm.mp ho
  have he : (a : ℂ)^2 + (b : ℂ)^2 = 1 := by exact_mod_cast hn
  simp only [hx,hy,inner_add_left,inner_smul_left,ho,hi]
  simp [inner_self_eq_norm_sq_to_K,nu,nw]
  constructor
  · calc
      u = ((a : ℂ)^2 + (b : ℂ)^2) • u := by rw [he,one_smul]
      _ = _ := by module
  · calc
      w = ((a : ℂ)^2 + (b : ℂ)^2) • w := by rw [he,one_smul]
      _ = _ := by module

theorem eig_column (K : E →L[ℂ] E) {m k h d a b r : ℝ}
    (ku : K u = ((m - k*d : ℝ) : ℂ) • u + ((k*h : ℝ) : ℂ) • w)
    (kw : K w = ((k*h : ℝ) : ℂ) • u + ((m + k*d : ℝ) : ℂ) • w)
    (ha : -d * a + h * b = r * a) (hb : h * a + d * b = r * b) :
    K ((a : ℂ) • u + (b : ℂ) • w) =
      ((m + k*r : ℝ) : ℂ) • ((a : ℂ) • u + (b : ℂ) • w) := by
  have hu : a * (m - k*d) + b * (k*h) = (m + k*r) * a := by linear_combination k * ha
  have hw : a * (k*h) + b * (m + k*d) = (m + k*r) * b := by linear_combination k * hb
  rw [map_add,map_smul,map_smul,ku,kw,smul_add,smul_add,smul_add,add_add_add_comm]
  simp only [smul_smul,← add_smul,← Complex.ofReal_mul,← Complex.ofReal_add,hu,hw]

/-- The two effective columns determine both normalized eigendirections
and the full expansions of the marked and unmarked states. -/
theorem eigenbasis (hn : 2 ≤ n) (F : Submodule ℂ E) (K : E →L[ℂ] E)
    (hu : u ∈ F) (hw : w ∈ F) (nu : ‖u‖ = 1) (nw : ‖w‖ = 1) (ho : ⟪w,u⟫_ℂ = 0)
    (ku : K u = (((n : ℝ)-1+c/n - √(n : ℝ) * bias Δ n : ℝ) : ℂ) • u +
      ((√(n : ℝ) * hopping n : ℝ) : ℂ) • w)
    (kw : K w = ((√(n : ℝ) * hopping n : ℝ) : ℂ) • u +
      (((n : ℝ)-1+c/n + √(n : ℝ) * bias Δ n : ℝ) : ℂ) • w) :
    ∃ x y : E, x ∈ F ∧ y ∈ F ∧ ‖x‖ = 1 ∧ ‖y‖ = 1 ∧
      u = ⟪x,u⟫_ℂ • x + ⟪y,u⟫_ℂ • y ∧ w = ⟪x,w⟫_ℂ • x + ⟪y,w⟫_ℂ • y ∧
      K x = (energy Δ n c 1 : ℂ) • x ∧ K y = (energy Δ n c (-1) : ℂ) • y := by
  obtain ⟨a,b,hab,ha,hb⟩ := rotation_coefficients (hopping_pos hn) (bias Δ n)
  let x := (a : ℂ) • u + (b : ℂ) • w
  let y := -(b : ℂ) • u + (a : ℂ) • w
  have hs := rotation_split nu nw ho hab x y rfl rfl
  refine ⟨x,y,F.add_mem (F.smul_mem _ hu) (F.smul_mem _ hw),
    F.add_mem (F.smul_mem _ hu) (F.smul_mem _ hw), rotation_unit nu nw ho hab,
    ?_,hs.1,hs.2,?_,?_⟩
  · have h : (-b)^2 + a^2 = 1 := by rw [neg_sq,add_comm,hab]
    simpa only [y,Complex.ofReal_neg] using rotation_unit nu nw ho h
  · simpa only [x,energy,one_mul] using eig_column K ku kw ha hb
  · let r := omega (hopping n) (bias Δ n)
    have ha' : -bias Δ n * -b + hopping n * a = -r * -b := by
      unfold r
      linear_combination hb
    have hb' : hopping n * -b + bias Δ n * a = -r * a := by
      unfold r
      linear_combination -ha
    simpa only [y,energy,neg_one_mul,mul_neg,Complex.ofReal_neg] using eig_column K ku kw ha' hb'

end Thread.Load
