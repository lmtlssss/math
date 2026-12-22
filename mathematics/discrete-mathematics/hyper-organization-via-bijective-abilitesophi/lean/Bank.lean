import Born

/-! A coherent register for every intermediate output, with one common auxiliary pair.
Each turn mixes exactly one register with that pair, independently of the oracle. -/
noncomputable section
namespace Abilitesophi.Relative
open Real Conversion Finset
variable {Q : Type} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] {m : ℕ}

abbrev Deck (D : Device Q m) :=
  Bank (Dial.Register m) (ArraySpace D.K Q) D.T

theorem deck_ext {D : Device Q m} {x y : Deck D}
    (h : ∀ j, x.ofLp.1 j = y.ofLp.1 j) (g : x.ofLp.2 = y.ofLp.2) : x = y := by
  exact congrArg (WithLp.toLp 2) (Prod.ext (congrArg (WithLp.toLp 2) (funext h)) g :
    x.ofLp = y.ofLp)

def start (D : Device Q m) (w : Dial.Register m) : Deck D :=
  normalized (bank D.T (fun _ => w) 0)

def stage (D : Device Q m) (w : Dial.Register m) (O : Q ≃ₗᵢ[ℂ] Q) (j : ℕ) : Deck D :=
  normalized (bank D.T (fun k => if k < j then out D.U (useGate D O) w k else w)
    (aux D.U (useGate D O) w j))

def act (D : Device Q m) (O : Q ≃ₗᵢ[ℂ] Q) (x : Deck D) : Deck D :=
  pair x.ofLp.1 (ask (useGate D O) x.ofLp.2)

theorem start_norm (D : Device Q m) (w : Dial.Register m) (hw : ‖w‖ = 1) :
    ‖start D w‖ = 1 := by
  have ht : 0 < (D.T:ℝ) := by exact_mod_cast D.hT
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [start, normalized, norm_smul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _),mul_pow,inv_pow,Real.sq_sqrt ht.le,
    WithLp.prod_norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2]
  change _ * ((∑ _j : Fin D.T, ‖w‖^2) + ‖(0 : Pair (ArraySpace D.K Q))‖^2) = _
  simp [hw,ht.ne']

theorem stage_zero (D : Device Q m) (w : Dial.Register m) (O : Q ≃ₗᵢ[ℂ] Q) :
    stage D w O 0 = start D w := by simp [stage,start,aux]

theorem stage_end (D : Device Q m) (w : Dial.Register m) (O : Q ≃ₗᵢ[ℂ] Q) :
    stage D w O D.T = normalized (bank D.T (out D.U (useGate D O) w)
      (aux D.U (useGate D O) w D.T)) := by
  unfold stage
  apply congrArg normalized
  apply deck_ext
  · intro j
    exact ite_eq_left j.isLt
  · rfl

def mix (D : Device Q m) (i : Fin D.T) (x : Deck D) :=
  D.U (pair (x.ofLp.1 i) x.ofLp.2)

def replaceBlock (D : Device Q m) (i : Fin D.T) (x : Deck D) : Deck D :=
  pair (WithLp.toLp 2 fun j => if j = i then (mix D i x).ofLp.1 else x.ofLp.1 j)
    (mix D i x).ofLp.2

theorem mix_add (D : Device Q m) (i : Fin D.T) (x y : Deck D) :
    mix D i (x+y) = mix D i x + mix D i y := by
  unfold mix
  rw [← map_add]
  rfl

theorem mix_smul (D : Device Q m) (i : Fin D.T) (a : ℂ) (x : Deck D) :
    mix D i (a • x) = a • mix D i x := by
  unfold mix
  rw [← map_smul]
  rfl

theorem replace_norm (D : Device Q m) (i : Fin D.T) (x : Deck D) :
    ‖replaceBlock D i x‖ = ‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  conv_lhs => rw [WithLp.prod_norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2]
  conv_rhs => rw [WithLp.prod_norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2]
  change (∑ j, ‖(replaceBlock D i x).ofLp.1 j‖^2) + ‖(replaceBlock D i x).ofLp.2‖^2 =
    (∑ j, ‖x.ofLp.1 j‖^2) + ‖x.ofLp.2‖^2
  have h : ‖(mix D i x).ofLp.1‖^2 + ‖(mix D i x).ofLp.2‖^2 =
      ‖x.ofLp.1 i‖^2 + ‖x.ofLp.2‖^2 := by
    have he : ‖mix D i x‖^2 = ‖x.ofLp.1 i‖^2 + ‖x.ofLp.2‖^2 := by
      rw [mix, D.U.norm_map,WithLp.prod_norm_sq_eq_of_L2]
      rfl
    rw [WithLp.prod_norm_sq_eq_of_L2] at he
    exact he
  rw [← add_sum_erase _ _ (mem_univ i),← add_sum_erase _ (fun j => ‖x.ofLp.1 j‖^2)
    (mem_univ i), add_comm _ (∑ j ∈ univ.erase i, ‖(replaceBlock D i x).ofLp.1 j‖^2),
    add_comm _ (∑ j ∈ univ.erase i, ‖x.ofLp.1 j‖^2),add_assoc,add_assoc]
  apply congrArg₂ (· + ·)
  · apply sum_congr rfl
    intro j hj
    have hji := (mem_erase.mp hj).1
    simp [replaceBlock,pair,hji]
  · simpa [replaceBlock,pair] using h

variable [FiniteDimensional ℂ Q]

def turn (D : Device Q m) (i : Fin D.T) : Deck D ≃ₗᵢ[ℂ] Deck D :=
  let L : Deck D →ₗ[ℂ] Deck D :=
    { toFun := replaceBlock D i
      map_add' := by
        intro x y
        apply deck_ext
        · intro j
          by_cases h : j = i <;> simp [replaceBlock,pair,h,mix_add]
        · simp [replaceBlock,pair,mix_add]
      map_smul' := by
        intro a x
        apply deck_ext
        · intro j
          by_cases h : j = i <;> simp [replaceBlock,pair,h,mix_smul]
        · simp [replaceBlock,pair,mix_smul] }
  let f : Deck D →ₗᵢ[ℂ] Deck D :=
    { toLinearMap := L, norm_map' := replace_norm D i }
  f.toLinearIsometryEquiv rfl

omit [FiniteDimensional ℂ Q] in
theorem act_normalized (D : Device Q m) (O : Q ≃ₗᵢ[ℂ] Q) (x : Deck D) :
    act D O (normalized x) = normalized (act D O x) := by
  unfold act normalized ask
  simp [pair,map_smul]
  rfl

theorem stage_succ (D : Device Q m) (w : Dial.Register m) (O : Q ≃ₗᵢ[ℂ] Q)
    (i : Fin D.T) :
    turn D i (act D O (stage D w O i.val)) = stage D w O (i.val+1) := by
  unfold stage
  rw [act_normalized,normalized,normalized,map_smul]
  apply congrArg (_ • ·)
  let U := useGate D O
  let f := fun j => if j < i.val then out D.U U w j else w
  let x : Deck D := act D O (bank D.T f (aux D.U U w i.val))
  have hm : mix D i x = step D.U U w (aux D.U U w i.val) := by
    change D.U (pair (f i.val) _) = _
    have h : f i.val = w := ite_eq_right (lt_irrefl _)
    rw [h]
    rfl
  change replaceBlock D i x = _
  apply deck_ext
  · intro j
    change (if j = i then (mix D i x).ofLp.1 else f j.val) =
      if j.val < i.val+1 then out D.U U w j.val else w
    rw [hm]
    by_cases h : j = i
    · subst j
      rw [ite_eq_left rfl,ite_eq_left (Nat.lt_succ_self _)]
      rfl
    · rw [ite_eq_right h]
      have h' : j.val ≠ i.val := fun e => h (Fin.ext e)
      have h'' : j.val < i.val+1 ↔ j.val < i.val := by omega
      simp only [f,h'']
  · change (mix D i x).ofLp.2 = aux D.U U w (i.val+1)
    rw [hm,aux]

def fourier (D : Device Q m) (hm : 0 < m) : Deck D ≃ₗᵢ[ℂ] Deck D :=
  let P := LinearIsometryEquiv.piLpCongrRight 2 (fun _ : Fin D.T => Dial.unit hm)
  let L : Deck D →ₗ[ℂ] Deck D :=
    { toFun := fun x => pair (P x.ofLp.1) x.ofLp.2
      map_add' := by
        intro x y
        change pair (P (x.ofLp.1 + y.ofLp.1)) _ = _
        rw [map_add]
        rfl
      map_smul' := by
        intro a x
        change pair (P (a • x.ofLp.1)) _ = _
        rw [map_smul]
        rfl }
  let f : Deck D →ₗᵢ[ℂ] Deck D :=
    { toLinearMap := L
      norm_map' := by
        intro x
        apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
        conv_lhs => rw [WithLp.prod_norm_sq_eq_of_L2]
        conv_rhs => rw [WithLp.prod_norm_sq_eq_of_L2]
        change ‖P x.ofLp.1‖^2 + ‖x.ofLp.2‖^2 = _
        rw [P.norm_map]
        rfl }
  f.toLinearIsometryEquiv rfl

theorem fourier_end (D : Device Q m) (w : Dial.Register m) (O : Q ≃ₗᵢ[ℂ] Q)
    (hm : 0 < m) :
    fourier D hm (stage D w O D.T) = normalized (bank D.T
      (fun j => Dial.unit hm (out D.U (useGate D O) w j)) (aux D.U (useGate D O) w D.T)) := by
  rw [stage_end,normalized,normalized,map_smul]
  rfl

end Abilitesophi.Relative
