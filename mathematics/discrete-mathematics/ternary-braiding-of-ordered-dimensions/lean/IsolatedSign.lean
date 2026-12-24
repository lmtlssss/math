import CliquePlane

/-! Destructive interference at the shared entrances and the exact isolated
orbit. Only the two aligned words of the register are used. -/
noncomputable section
namespace Thread.Isolated
open Complex Finset Clique

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {H F : E →L[ℂ] E} {n : ℕ} {e R L : Fin n → E} {a : Fin 3 → E} {w : Fin n}

/-- The bare search path in the rotating frame. -/
def bare (e : Fin n → E) (w : Fin n) (t : ℝ) : E :=
  (↑(Real.cos (Real.sqrt ↑n * t)) : ℂ) • uniform e -
    (I * ↑(Real.sin (Real.sqrt ↑n * t)) : ℂ) • e w

@[simp] theorem bare_zero (e : Fin n → E) (w : Fin n) :
    bare e w 0 = uniform e := by simp [bare]

theorem bare_deriv (hn : 2 ≤ n)
    (hcore : ∀ i, H (e i) = coreColumn e (fun _ => 0) w i) (t : ℝ) :
    HasDerivAt (bare e w) ((-I) • H (bare e w t)) t := by
  have hp : 0 < n := by omega
  let k := Real.sqrt ↑n
  have hs : H (uniform e) = (k : ℂ) • e w := by
    rw [launch_action hp hcore]
    simp [uniform,k]
  have hw : H (e w) = (k : ℂ) • uniform e := by
    rw [hcore,coreColumn,ite_eq_left rfl,sub_add_cancel,sum_eq hp]
    simp [k]
  have ht : HasDerivAt (fun v : ℝ => k * v) k t := by
    simpa only [mul_one] using (hasDerivAt_id' t).const_mul k
  have hc := ((Real.hasDerivAt_cos (k * t)).comp t ht).ofReal_comp
  have hv := ((Real.hasDerivAt_sin (k * t)).comp t ht).ofReal_comp
  have hd := (hc.smul_const (uniform e)).sub ((hv.const_mul I).smul_const (e w))
  change HasDerivAt (bare e w) _ t at hd
  convert hd using 1
  change (-I) • H ((↑(Real.cos (k * t)) : ℂ) • uniform e -
    (I * ↑(Real.sin (k * t)) : ℂ) • e w) = _
  rw [map_sub,map_smul,map_smul,hs,hw]
  simp only [ofReal_mul,ofReal_neg,smul_sub,smul_smul]
  rw [show (-I) * (I * ↑(Real.sin (k * t)) * (k : ℂ)) =
      ↑(Real.sin (k * t)) * (k : ℂ) by
        linear_combination -(↑(Real.sin (k * t)) * (k : ℂ)) * Complex.I_sq]
  module

theorem orbit (hn : 2 ≤ n)
    (hcore : ∀ i, H (e i) = coreColumn e (fun _ => 0) w i)
    {u : ℝ → E} (hu : u 0 = uniform e)
    (hd : ∀ t, HasDerivAt u ((-Complex.I) • H (u t)) t) : u = bare e w := by
  exact ODE_solution_unique_univ (v := fun _ z => (-I) • H z)
    (s := fun _ => Set.univ) (t₀ := 0)
    (fun _ => ((-I • H).lipschitzWith).lipschitzOnWith)
    (fun t => ⟨hd t, Set.mem_univ _⟩)
    (fun t => ⟨bare_deriv hn hcore t, Set.mem_univ _⟩)
    (by rw [hu,bare_zero])

theorem bypass (hn : 2 ≤ n)
    (hcore : ∀ i, H (e i) = coreColumn e (fun _ => 0) w i)
    (fe : ∀ i, F (e i) = 0) {u : ℝ → E} (hu : u 0 = uniform e)
    (hd : ∀ t, HasDerivAt u ((-Complex.I) • H (u t)) t) (t : ℝ) :
    F (u t) = 0 := by
  rw [orbit hn hcore hu hd,bare,map_sub,map_smul,map_smul,uniform_zero fe,fe]
  simp

/-- Perfect transfer in the isolated sector. -/
theorem transfer (hn : 2 ≤ n)
    (hcore : ∀ i, H (e i) = coreColumn e (fun _ => 0) w i)
    {u : ℝ → E} (hu : u 0 = uniform e)
    (hd : ∀ t, HasDerivAt u ((-Complex.I) • H (u t)) t) :
    u (Real.pi / (2 * Real.sqrt ↑n)) = (-I) • e w := by
  have hp : 0 < n := by omega
  have hz : 0 < Real.sqrt ↑n := by positivity
  rw [orbit hn hcore hu hd,bare,
    show Real.sqrt ↑n * (Real.pi / (2 * Real.sqrt ↑n)) = Real.pi / 2 by field_simp]
  simp

/-- Both aligned words couple to each entrance with the same amplitude. -/
def coefficient : ℂ := (↑(Real.sqrt 2) : ℂ)⁻¹

theorem coeff_twice : 2 * coefficient * coefficient = 1 := by
  have hs : (↑(Real.sqrt 2) : ℂ) * ↑(Real.sqrt 2) = 2 := by
    rw [← ofReal_mul,Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2),ofReal_ofNat]
  have hp : (↑(Real.sqrt 2) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by positivity)
  unfold coefficient
  field_simp
  rw [sq,hs]

def wordColumn (e : Fin n → E) (a : Fin 3 → E) (w i : Fin n) : E :=
  (∑ j, e j) - (n : ℂ) • e i + (if i = w then (n : ℂ) • e i else 0) +
    coefficient • ∑ j, a j

def plus (R L : Fin n → E) (i : Fin n) : E := coefficient • (R i + L i)

def minus (R L : Fin n → E) (i : Fin n) : E := coefficient • (R i - L i)

theorem bright_columns (hR : ∀ i, H (R i) = wordColumn R a w i)
    (hL : ∀ i, H (L i) = wordColumn L a w i) (i : Fin n) :
    H (plus R L i) = coreColumn (plus R L) a w i := by
  have hcollapse (v : E) : coefficient • (coefficient • v + coefficient • v) = v := by
    rw [← two_smul ℂ,smul_smul,smul_smul,mul_comm coefficient 2,coeff_twice,one_smul]
  simp only [plus,map_smul,map_add,hR,hL,wordColumn,coreColumn,
    ← Finset.smul_sum,Finset.sum_add_distrib]
  conv_rhs => enter [2]; rw [← hcollapse (∑ j, a j)]
  split_ifs <;> module

theorem dark_columns (hR : ∀ i, H (R i) = wordColumn R a w i)
    (hL : ∀ i, H (L i) = wordColumn L a w i) (i : Fin n) :
    H (minus R L i) = coreColumn (minus R L) (fun _ => 0) w i := by
  simp only [minus,map_smul,map_sub,hR,hL,wordColumn,coreColumn,
    ← Finset.smul_sum,Finset.sum_sub_distrib,Finset.sum_const_zero,add_zero]
  split_ifs <;> module

theorem entrance_columns (h : ∀ j, H (a j) =
    coefficient • (∑ i, R i) + coefficient • (∑ i, L i) - a j) (j : Fin 3) :
    H (a j) = (∑ i, plus R L i) - a j := by
  simp only [h,plus,← Finset.smul_sum,sum_add_distrib,smul_add]

theorem plus_orthonormal (hR : Orthonormal ℂ R) (hL : Orthonormal ℂ L)
    (hRL : ∀ i j, inner ℂ (R i) (L j) = 0) :
    Orthonormal ℂ (plus R L) := by
  have hLR (i j : Fin n) : inner ℂ (L i) (R j) = 0 := by
    rw [← inner_conj_symm,hRL,map_zero]
  have hc : (starRingEnd ℂ) coefficient = coefficient := by
    simp [coefficient]
  rw [orthonormal_iff_ite]
  intro i j
  simp only [plus,inner_smul_left,inner_smul_right,hc,inner_add_left,inner_add_right,
    orthonormal_iff_ite.mp hR,orthonormal_iff_ite.mp hL,hRL,hLR,zero_add,add_zero]
  by_cases h : i = j
  · rw [ite_eq_left h]
    linear_combination coeff_twice
  · simp [h]

theorem minus_orthonormal (hR : Orthonormal ℂ R) (hL : Orthonormal ℂ L)
    (hRL : ∀ i j, inner ℂ (R i) (L j) = 0) :
    Orthonormal ℂ (minus R L) := by
  have hLR (i j : Fin n) : inner ℂ (L i) (R j) = 0 := by
    rw [← inner_conj_symm,hRL,map_zero]
  have hc : (starRingEnd ℂ) coefficient = coefficient := by
    simp [coefficient]
  rw [orthonormal_iff_ite]
  intro i j
  simp only [minus,inner_smul_left,inner_smul_right,hc,inner_sub_left,inner_sub_right,
    orthonormal_iff_ite.mp hR,orthonormal_iff_ite.mp hL,hRL,hLR,zero_sub,sub_zero]
  by_cases h : i = j
  · rw [ite_eq_left h]
    linear_combination coeff_twice
  · simp [h]

theorem opposite_signs (hR : Orthonormal ℂ R) (hL : Orthonormal ℂ L)
    (hRL : ∀ i j, inner ℂ (R i) (L j) = 0) (i j : Fin n) :
    inner ℂ (plus R L i) (minus R L j) = 0 := by
  have hLR : inner ℂ (L i) (R j) = 0 := by rw [← inner_conj_symm,hRL,map_zero]
  simp only [plus,minus,inner_smul_left,inner_smul_right,inner_add_left,inner_sub_right,
    orthonormal_iff_ite.mp hR,orthonormal_iff_ite.mp hL,hRL,hLR,zero_add,add_zero,
    sub_self,mul_zero]

theorem projected_zero (fr : ∀ i, F (R i) = 0) (fl : ∀ i, F (L i) = 0) (i : Fin n) :
    F (plus R L i) = 0 ∧ F (minus R L i) = 0 := by
  simp [plus,minus,fr,fl]

theorem projected_fixed (fr : ∀ i, F (R i) = R i) (fl : ∀ i, F (L i) = L i) (i : Fin n) :
    F (plus R L i) = plus R L i ∧ F (minus R L i) = minus R L i := by
  simp [plus,minus,fr,fl]

end Thread.Isolated

