import SpectralTwins.Instances

/-!
# Theorems S3, S4, and S5: Retained Quotient Spines, Balanced-Ternary Witnesses, and Hydrostatic Split

1. **Theorem S3 (`ᑕ._G` / *The Unifier* T4 / *Aquarius* A18(c)):** Exact retained-boundary
   factorization `O = g ∘ π ↔ ker(π) ⊆ ker(O)`, common quotient-spine conjugacy across
   representations, and monomial permutation invariance `S_m × S_n` of `exactOneCount`.
2. **Theorem S4 (Balanced-Ternary Realizability & Trit-Ceiling Clipping):** `PST-009-U` possesses
   an exact balanced-ternary witness `x_U* = (1,1,0,0,0,0,1,-1,1) ∈ {-1,0,1}^9` with `AU * x_U* = 1`,
   identical `𝔽_3` solution counts (`3` each), and fails unsigned `{0,1}^9` feasibility solely
   where Clause 1 drives the *Unifier* T6 / *Aquarius* A10 carry-trit `x_1 + x_2` to `2`.
3. **Theorem S5 (Hydrostatic Three-Branch Split & Nullity-One Criterion):** Under `A * 1 = 3 * 1`,
   `A x = 1 ↔ A (3x - 1) = 0` and `x ∈ {0,1}^n ↔ ∀ j, 3 x_j - 1 ∈ {-1, 2}`, deriving Poole's
   nullity-one two-value kernel criterion directly from three-branch junction equilibrium.
-/

namespace SpectralTwins

open scoped BigOperators Matrix

/-- Theorem S3(a) (*Exact State Contraction* `ᑕ._G` & *Unifier* Theorem T4):
    For a surjective projection `π : X → Q`, an observation `O : X → V` factors through `Q`
    if and only if `π` is a retained boundary for `O` (`π x₁ = π x₂ → O x₁ = O x₂`). -/
theorem S3_retained_boundary_iff {X Q V : Type*} (π : X → Q)
    (hsurj : Function.Surjective π) (O : X → V) :
    (∃ g : Q → V, ∀ x, O x = g (π x)) ↔ (∀ x₁ x₂, π x₁ = π x₂ → O x₁ = O x₂) := by
  constructor
  · rintro ⟨g, hg⟩ x₁ x₂ hπ
    rw [hg x₁, hg x₂, hπ]
  · intro hker
    refine ⟨fun q => O (Classical.choose (hsurj q)), ?_⟩
    intro x
    apply hker
    exact (Classical.choose_spec (hsurj (π x))).symm

/-- Discrete `k`-step iteration of a state transition map. -/
def iterStep {S : Type*} (Φ : S → S) : ℕ → S → S
  | 0, s => s
  | k + 1, s => Φ (iterStep Φ k s)

/-- Theorem S3(b) (*Aquarius* Theorem A18(c) common quotient spine):
    Two representations `(S₁, E₁, Φ₁, D₁)` and `(S₂, E₂, Φ₂, D₂)` projecting onto one retained
    quotient spine `(Q, E_Q, Φ_Q, D_Q)` compute the identical input-output map at every step `k`. -/
theorem S3_common_spine_transfer {I O S₁ S₂ Q : Type*}
    (E₁ : I → S₁) (Φ₁ : S₁ → S₁) (D₁ : S₁ → O) (π₁ : S₁ → Q)
    (E₂ : I → S₂) (Φ₂ : S₂ → S₂) (D₂ : S₂ → O) (π₂ : S₂ → Q)
    (EQ : I → Q) (ΦQ : Q → Q) (DQ : Q → O)
    (hE₁ : ∀ u, π₁ (E₁ u) = EQ u) (hΦ₁ : ∀ s, π₁ (Φ₁ s) = ΦQ (π₁ s)) (hD₁ : ∀ s, D₁ s = DQ (π₁ s))
    (hE₂ : ∀ u, π₂ (E₂ u) = EQ u) (hΦ₂ : ∀ s, π₂ (Φ₂ s) = ΦQ (π₂ s)) (hD₂ : ∀ s, D₂ s = DQ (π₂ s)) :
    ∀ (k : ℕ) (u : I), D₁ (iterStep Φ₁ k (E₁ u)) = D₂ (iterStep Φ₂ k (E₂ u)) := by
  have h1 : ∀ k s, π₁ (iterStep Φ₁ k s) = iterStep ΦQ k (π₁ s) := by
    intro k
    induction k with
    | zero => intro s; rfl
    | succ k ih => intro s; simp only [iterStep, hΦ₁, ih]
  have h2 : ∀ k s, π₂ (iterStep Φ₂ k s) = iterStep ΦQ k (π₂ s) := by
    intro k
    induction k with
    | zero => intro s; rfl
    | succ k ih => intro s; simp only [iterStep, hΦ₂, ih]
  intro k u
  rw [hD₁, hD₂, h1, h2, hE₁, hE₂]

/-- Clean Finset-sum characterization of `isExactOneModel`. -/
lemma isExactOneModel_iff {m n : ℕ} (A : Fin m → Fin n → ℕ) (x : Fin n → Bool) :
    isExactOneModel A x = true ↔ ∀ r : Fin m, ∑ c : Fin n, A r c * (x c).toNat = 1 := by
  unfold isExactOneModel
  rw [List.all_eq_true]
  have hfold : ∀ (r : Fin m) (l : List (Fin n)) (acc : ℕ),
      l.foldl (fun s c => s + A r c * (x c).toNat) acc = acc + (l.map (fun c => A r c * (x c).toNat)).sum := by
    intro r l
    induction l with
    | nil => intro acc; simp
    | cons hd tl ih =>
      intro acc
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      rw [ih]
      omega
  constructor
  · intro h r
    have hr := h r (List.mem_finRange r)
    rw [beq_iff_eq, hfold, zero_add] at hr
    have hsum : (List.map (fun c => A r c * (x c).toNat) (List.finRange n)).sum =
        ∑ c : Fin n, A r c * (x c).toNat := by
      rw [← Fin.sum_univ_def]
    omega
  · intro h r _
    rw [beq_iff_eq, hfold, zero_add]
    have hsum : (List.map (fun c => A r c * (x c).toNat) (List.finRange n)).sum =
        ∑ c : Fin n, A r c * (x c).toNat := by
      rw [← Fin.sum_univ_def]
    rw [hsum, h r]

/-- Theorem S3(c): Monomial permutations `(σ, τ) ∈ S_m × S_n` preserve `exactOneCount` identically. -/
theorem S3_monomial_invariance {m n : ℕ} (A : Fin m → Fin n → ℕ)
    (σ : Equiv.Perm (Fin m)) (τ : Equiv.Perm (Fin n)) :
    exactOneCount m n (fun r c => A (σ r) (τ c)) = exactOneCount m n A := by
  unfold exactOneCount
  apply Finset.card_bij (fun (x : Fin n → Bool) _ => x ∘ τ.symm)
  · intro x hx
    rw [Finset.mem_filter] at hx ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [isExactOneModel_iff] at hx ⊢
    intro r
    have hxr := hx.2 (σ.symm r)
    simp only [Equiv.apply_symm_apply] at hxr
    have hsum : ∑ c : Fin n, A r c * (x (τ.symm c)).toNat =
        ∑ c : Fin n, A r (τ c) * (x c).toNat := by
      rw [← Equiv.sum_comp τ (fun c => A r c * (x (τ.symm c)).toNat)]
      simp
    simpa [Function.comp] using hsum.trans hxr
  · intro x₁ _ x₂ _ heq
    funext c
    have h := congr_fun heq (τ c)
    simpa using h
  · intro y hy
    refine ⟨y ∘ τ, ?_, ?_⟩
    · rw [Finset.mem_filter] at hy ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [isExactOneModel_iff] at hy ⊢
      intro r
      have hsum : ∑ c : Fin n, A (σ r) (τ c) * (y (τ c)).toNat =
          ∑ c : Fin n, A (σ r) c * (y c).toNat :=
        Equiv.sum_comp τ (fun c => A (σ r) c * (y c).toNat)
      simpa [Function.comp] using hsum.trans (hy.2 (σ r))
    · funext c
      simp

/-- Exact balanced-ternary witness `x_U* = (+1, +1, 0, 0, 0, 0, +1, -1, +1)` for `PST-009-U`. -/
def witnessAUTernary : Fin 9 → ℤ :=
  ![1, 1, 0, 0, 0, 0, 1, -1, 1]

/-- Theorem S4(a): `witnessAUTernary` lies in `{-1, 0, 1}^9` and satisfies `AU * x_U* = 1` over `ℤ`,
    with Clause 1 reaching carry-trit `x_1 + x_2 = 2` compensated by retrograde `x_8 = -1`. -/
theorem S4_balanced_ternary_witness_AU :
    (∀ j : Fin 9, witnessAUTernary j ∈ ({-1, 0, 1} : Set ℤ)) ∧
    (∀ i : Fin 9, ∑ j : Fin 9, AU i j * witnessAUTernary j = 1) ∧
    (witnessAUTernary 0 + witnessAUTernary 1 = 2 ∧ witnessAUTernary 7 = -1) := by
  refine ⟨?_, ?_, ?_⟩
  · intro j; fin_cases j <;> simp [witnessAUTernary]
  · decide
  · decide

/-- Algebraic unimodular count lemma over `ZMod 3`: any `9 × 9` integer matrix `A` with Smith form
    `L * A * R = smithDiag8` (`L, R ∈ GL_9(ℤ)`) and `(L * 1) 8 = 0` has exactly `3` solutions to
    `A x = 1` over `ZMod 3` (parameterized bijectively by the single free coordinate `t : ZMod 3`). -/
lemma mod3_sol_card_eq_three (A L Linv R Rinv : Matrix (Fin 9) (Fin 9) ℤ)
    (hL1 : L * Linv = 1) (hL2 : Linv * L = 1)
    (hR1 : R * Rinv = 1) (hR2 : Rinv * R = 1)
    (hSNF : L * A * R = smithDiag8)
    (hL8 : ∑ j : Fin 9, L 8 j = 0) :
    (Finset.univ.filter (fun x : Fin 9 → ZMod 3 =>
      ∀ i : Fin 9, ∑ j : Fin 9, (A i j : ZMod 3) * x j = 1)).card = 3 := by
  let f := Int.castRingHom (ZMod 3)
  let Am := A.map f
  let Lm := L.map f
  let Lmi := Linv.map f
  let Rm := R.map f
  let Rmi := Rinv.map f
  let Dm := smithDiag8.map f
  have hLm1 : Lm * Lmi = 1 := by
    dsimp [Lm, Lmi]; rw [← Matrix.map_mul, hL1, Matrix.map_one f (map_zero f) (map_one f)]
  have hLm2 : Lmi * Lm = 1 := by
    dsimp [Lm, Lmi]; rw [← Matrix.map_mul, hL2, Matrix.map_one f (map_zero f) (map_one f)]
  have hRm1 : Rm * Rmi = 1 := by
    dsimp [Rm, Rmi]; rw [← Matrix.map_mul, hR1, Matrix.map_one f (map_zero f) (map_one f)]
  have hRm2 : Rmi * Rm = 1 := by
    dsimp [Rm, Rmi]; rw [← Matrix.map_mul, hR2, Matrix.map_one f (map_zero f) (map_one f)]
  have hDm : Lm * Am * Rm = Dm := by
    dsimp [Lm, Am, Rm, Dm]; rw [← Matrix.map_mul, ← Matrix.map_mul, hSNF]
  let b : Fin 9 → ZMod 3 := Lm.mulVec (fun _ => 1)
  have hb8 : b 8 = 0 := by
    dsimp [b, Lm, Matrix.mulVec, dotProduct]
    have hsum : ∑ j : Fin 9, f (L 8 j) * (1 : ZMod 3) = f (∑ j : Fin 9, L 8 j) := by
      simp [map_sum]
    rw [hsum, hL8, map_zero]
  have hDmul : ∀ (y : Fin 9 → ZMod 3) (i : Fin 9),
      Dm.mulVec y i = if i = 8 then 0 else y i := by
    intro y i
    fin_cases i <;> simp [Dm, smithDiag8, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, f]
  -- Bijection between `ZMod 3` and the solution set: `t ↦ R * (fun i => if i = 8 then t else b i)`
  let g : ZMod 3 → (Fin 9 → ZMod 3) := fun t => Rm.mulVec (fun i => if i = 8 then t else b i)
  suffices h : (Finset.univ.filter (fun x : Fin 9 → ZMod 3 =>
      ∀ i : Fin 9, ∑ j : Fin 9, (A i j : ZMod 3) * x j = 1)).card =
      (Finset.univ : Finset (ZMod 3)).card by
    rw [h]; decide
  symm
  apply Finset.card_bij (fun t _ => g t)
  · intro t _
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    have hvec : Am.mulVec (g t) = fun _ => 1 := by
      have h1 : Lm.mulVec (Am.mulVec (g t)) = b := by
        dsimp [g]
        rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hDm]
        ext i
        rw [hDmul]
        by_cases hi : i = 8
        · subst hi; simp [hb8]
        · simp [hi]
      calc Am.mulVec (g t) = (Lmi * Lm).mulVec (Am.mulVec (g t)) := by rw [hLm2, Matrix.one_mulVec]
        _ = Lmi.mulVec (Lm.mulVec (Am.mulVec (g t))) := by rw [← Matrix.mulVec_mulVec]
        _ = Lmi.mulVec (Lm.mulVec (fun _ => 1)) := by rw [h1]
        _ = (Lmi * Lm).mulVec (fun _ => 1) := by rw [Matrix.mulVec_mulVec]
        _ = fun _ => 1 := by rw [hLm2, Matrix.one_mulVec]
    intro i
    exact congr_fun hvec i
  · intro t₁ _ t₂ _ heq
    have hy : Rmi.mulVec (g t₁) = Rmi.mulVec (g t₂) := congr_arg Rmi.mulVec heq
    dsimp [g] at hy
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hRm2, Matrix.one_mulVec, Matrix.one_mulVec] at hy
    have h8 := congr_fun hy 8
    simpa using h8
  · intro x hx
    rw [Finset.mem_filter] at hx
    let y : Fin 9 → ZMod 3 := Rmi.mulVec x
    refine ⟨y 8, Finset.mem_univ _, ?_⟩
    have hAx : Am.mulVec x = fun _ => 1 := funext hx.2
    have hDy : Dm.mulVec y = b := by
      dsimp [y, b]
      rw [← hDm, Matrix.mulVec_mulVec, Matrix.mul_assoc (Lm * Am), hRm1, Matrix.mul_one,
          ← Matrix.mulVec_mulVec, hAx]
    have hy_eq : (fun i => if i = 8 then y 8 else b i) = y := by
      ext i
      by_cases hi : i = 8
      · subst hi; simp
      · simp only [hi, ↓reduceIte]
        have hdi := congr_fun hDy i
        rw [hDmul] at hdi
        simpa [hi] using hdi.symm
    dsimp [g]
    rw [hy_eq]
    dsimp [y]
    rw [Matrix.mulVec_mulVec, hRm1, Matrix.one_mulVec]

/-- Theorem S4(b): Over `ℤ/3ℤ` (`ZMod 3`), both `AU x = 1` and `AS x = 1` have exactly `3` solutions. -/
theorem S4_mod3_counts_equal :
    (Finset.univ.filter (fun x : Fin 9 → ZMod 3 =>
      ∀ i : Fin 9, ∑ j : Fin 9, (AU i j : ZMod 3) * x j = 1)).card = 3 ∧
    (Finset.univ.filter (fun x : Fin 9 → ZMod 3 =>
      ∀ i : Fin 9, ∑ j : Fin 9, (AS i j : ZMod 3) * x j = 1)).card = 3 := by
  have hU := S1_smith_unimodular_U
  have hS := S1_smith_unimodular_S
  refine ⟨mod3_sol_card_eq_three AU LU LUinv RU RUinv hU.1 hU.2.1 hU.2.2.1 hU.2.2.2.1 hU.2.2.2.2 (by decide),
          mod3_sol_card_eq_three AS LS LSinv RS RSinv hS.1 hS.2.1 hS.2.2.1 hS.2.2.2.1 hS.2.2.2.2 (by decide)⟩

/-- Theorem S4(c) (*Unifier* Theorem T6 / *Aquarius* Theorem A10 carry-trit ceiling law):
    For binary rails `a, b, c ∈ Bool`, `a + b + c = 1` holds if and only if the pair carry-trit
    `t = a + b` stays below ceiling `2` (`t ≤ 1`, carry rail `w = [t ≥ 2] = 0`) and `c = 1 - t`. -/
theorem S4_trit_ceiling_iff (a b c : Bool) :
    a.toNat + b.toNat + c.toNat = 1 ↔
      (a.toNat + b.toNat ≤ 1 ∧ c.toNat = 1 - (a.toNat + b.toNat)) := by
  cases a <;> cases b <;> cases c <;> decide

/-- Theorem S5(a) (Hydrostatic three-branch junction decomposition, *Aquarius* Theorem A10):
    When every row of `A : Fin m → Fin n → ℚ` sums to `3`, `A x = 1` holds iff `3x - 1 ∈ ker(A)`,
    and `x_j ∈ {0, 1}` holds iff `3 x_j - 1 ∈ {-1, 2}`. -/
theorem S5_hydrostatic_junction_split {m n : ℕ} (A : Fin m → Fin n → ℚ)
    (hcubic : ∀ i : Fin m, ∑ j : Fin n, A i j = 3) (x : Fin n → ℚ) :
    ((∀ i : Fin m, ∑ j : Fin n, A i j * x j = 1) ↔
      (∀ i : Fin m, ∑ j : Fin n, A i j * (3 * x j - 1) = 0)) ∧
    ((∀ j : Fin n, x j = 0 ∨ x j = 1) ↔
      (∀ j : Fin n, 3 * x j - 1 = -1 ∨ 3 * x j - 1 = 2)) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro hx i
    have hsub : ∑ j : Fin n, A i j * (3 * x j - 1) =
        3 * (∑ j : Fin n, A i j * x j) - ∑ j : Fin n, A i j := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hsub, hx i, hcubic i]
    ring
  · intro hker i
    have hsub : ∑ j : Fin n, A i j * (3 * x j - 1) =
        3 * (∑ j : Fin n, A i j * x j) - ∑ j : Fin n, A i j := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    have hi := hker i
    rw [hsub, hcubic i] at hi
    linarith
  · intro hbool j
    rcases hbool j with h0 | h1 <;> [left; right] <;> linarith
  · intro htwo j
    rcases htwo j with hm1 | hp2 <;> [left; right] <;> linarith

/-- Theorem S5(b) (General nullity-one Boolean criterion over `ℚ`):
    If `A * 1 = 3 * 1` and `ker(A) = span{v}` (`∀ w, A w = 0 ↔ ∃ s, w = s • v`) with `v ≠ 0`,
    then a `{0,1}`-valued solution exists iff some `t ≠ 0` satisfies `∀ j, v j = -t ∨ v j = 2 * t`. -/
theorem S5_nullity_one_boolean_iff {m n : ℕ} (A : Fin m → Fin n → ℚ)
    (hcubic : ∀ i : Fin m, ∑ j : Fin n, A i j = 3)
    (v : Fin n → ℚ) (hv_ne : ∃ j₀, v j₀ ≠ 0)
    (hker : ∀ w : Fin n → ℚ, (∀ i, ∑ j, A i j * w j = 0) ↔ ∃ s : ℚ, ∀ j, w j = s * v j) :
    (∃ x : Fin n → ℚ, (∀ j, x j = 0 ∨ x j = 1) ∧ (∀ i, ∑ j, A i j * x j = 1)) ↔
      (∃ t : ℚ, t ≠ 0 ∧ ∀ j, v j = -t ∨ v j = 2 * t) := by
  constructor
  · rintro ⟨x, hxbool, hxsol⟩
    have hsplit := S5_hydrostatic_junction_split A hcubic x
    have hwker := hsplit.1.mp hxsol
    have hwtwo := hsplit.2.mp hxbool
    obtain ⟨s, hs⟩ := (hker (fun j => 3 * x j - 1)).mp hwker
    have hs_ne : s ≠ 0 := by
      intro hs0
      obtain ⟨j₀, _⟩ := hv_ne
      have hj := hs j₀
      rw [hs0, zero_mul] at hj
      rcases hwtwo j₀ with h1 | h2 <;> linarith
    refine ⟨s⁻¹, inv_ne_zero hs_ne, fun j => ?_⟩
    have hj := hs j
    rcases hwtwo j with h1 | h2
    · left
      have : s * v j = -1 := by linarith
      calc v j = s⁻¹ * (s * v j) := by field_simp [hs_ne]
        _ = s⁻¹ * (-1) := by rw [this]
        _ = -s⁻¹ := by ring
    · right
      have : s * v j = 2 := by linarith
      calc v j = s⁻¹ * (s * v j) := by field_simp [hs_ne]
        _ = s⁻¹ * 2 := by rw [this]
        _ = 2 * s⁻¹ := by ring
  · rintro ⟨t, ht_ne, hvt⟩
    let x : Fin n → ℚ := fun j => (v j + t) / (3 * t)
    refine ⟨x, ?_, ?_⟩
    · intro j
      dsimp [x]
      rcases hvt j with hm1 | hp2
      · left; rw [hm1]; field_simp [ht_ne]; ring
      · right; rw [hp2]; field_simp [ht_ne]; ring
    · have hsplit := S5_hydrostatic_junction_split A hcubic x
      apply hsplit.1.mpr
      apply (hker (fun j => 3 * x j - 1)).mpr
      refine ⟨t⁻¹, fun j => ?_⟩
      dsimp [x]
      field_simp [ht_ne]
      ring

/-- Exact kernel generators `vU` and `vS` for Poole's twins. -/
def vU : Fin 9 → ℤ := ![2, 2, -1, -1, -1, -1, 2, -4, 2]
def vS : Fin 9 → ℤ := ![-1, -1, -1, -1, -1, 2, 2, -1, 2]

theorem S5_kernel_generators_U_S :
    (∀ i : Fin 9, ∑ j : Fin 9, AU i j * vU j = 0) ∧
    (∀ i : Fin 9, ∑ j : Fin 9, AS i j * vS j = 0) ∧
    (vU 0 = 2 ∧ vU 2 = -1 ∧ vU 7 = -4) ∧
    (∀ j : Fin 9, vS j = -1 ∨ vS j = 2) := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  intro j; fin_cases j <;> decide

end SpectralTwins
