import Reindex

/-! A rectangular preparation register has N output labels and d environment
labels. Changing a query index by a permutation preserves the entire circuit,
including reverse controls, and preserves every Born event. -/
noncomputable section
namespace Abilitesophi.Bridge
open Circuit Heavy Real
open scoped InnerProductSpace

abbrev Full (N d : ℕ) := Fin N × Fin d

variable {N d : ℕ}

def fullZero (hn : 2 ≤ N) (hd : 0 < d) : Space (Full N d) :=
  EuclideanSpace.single (⟨0,by omega⟩,⟨0,hd⟩) 1

def fullEnc (_hn : 2 ≤ N) (_hd : 0 < d) :
    Circuit.Space (Full N d) ≃ₗᵢ[ℂ] Relative.Reg N (Circuit.Space (Fin d)) where
  toFun u := WithLp.toLp 2 (row u)
  invFun v := WithLp.toLp 2 (fun p => v p.1 p.2)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' u := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [PiLp.norm_sq_eq_of_L2,row_norm u]
    rfl

def fullEntropy (hn : 2 ≤ N) (hd : 0 < d) (U : Gate (Full N d)) :=
  -∑ i, ‖row (U (fullZero hn hd)) i‖^2 * log (‖row (U (fullZero hn hd)) i‖^2)

def fullPurified (hn : 2 ≤ N) (hd : 0 < d) (U : Gate (Full N d)) : Prop :=
  ∀ i j, i ≠ j → ⟪row (U (fullZero hn hd)) i, row (U (fullZero hn hd)) j⟫_ℂ = 0

theorem fullBlank (hn : 2 ≤ N) (hd : 0 < d) :
    ‖fullEnc hn hd (fullZero hn hd)‖ = 1 := by
  simp [fullZero,PiLp.norm_single]

theorem fullAgree (hn : 2 ≤ N) (hd : 0 < d) (U : Gate (Full N d)) :
    Relative.entropyOf (fullEnc hn hd (U (fullZero hn hd))) = fullEntropy hn hd U := rfl

variable {A D E : Type} [Fintype A] [Fintype D] [Fintype E]

def perm (e : D ≃ E) : Space E ≃ₗᵢ[ℂ] Space D where
  toFun u := WithLp.toLp 2 (fun i => u (e i))
  invFun v := WithLp.toLp 2 (fun j => v (e.symm j))
  left_inv u := by
    ext p : 1
    simp
  right_inv v := by
    ext p : 1
    simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' u := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq u]
    exact Equiv.sum_comp e (fun i => ‖u i‖^2)

def lifts (e : D ≃ E) (U : Gate D) : Gate E := ((perm e).trans U).trans (perm e).symm

theorem perm_branch (e : D ≃ E) (U : Gate D) (m : Mode) (x : Space E) :
    branch U m (perm e x) = perm e (branch (lifts e U) m x) := by
  cases m with
  | idle => rfl
  | forward =>
    change U (perm e x) = perm e ((perm e).symm (U (perm e x)))
    rw [LinearIsometryEquiv.apply_symm_apply]
  | reverse =>
    change U.symm (perm e x) = perm e ((perm e).symm (U.symm (perm e x)))
    rw [LinearIsometryEquiv.apply_symm_apply]

def extend (e : D ≃ E) : State A E ≃ₗᵢ[ℂ] State A D :=
  perm ((Equiv.refl A).prodCongr e)

theorem perm_query (e : D ≃ E) (U : Gate D) (m : A → Mode) (x : State A E) :
    query U m (extend e x) = extend e (query (lifts e U) m x) := by
  ext p : 1
  exact congrArg (fun y : Space D => y p.2) (perm_branch e U (m p.1) (row x p.1))

def transfer (e : D ≃ E) (M : Machine A E) : Machine A D where
  start := extend e M.start
  unit := by rw [LinearIsometryEquiv.norm_map,M.unit]
  control := M.control
  gate n := ((extend e).symm.trans (M.gate n)).trans (extend e)
  read p := M.read (p.1,e p.2)

theorem perm_layer (e : D ≃ E) (M : Machine A E) (U : Gate D) (n : ℕ) (x : State A E) :
    layer (transfer e M) U n (extend e x) = extend e (layer M (lifts e U) n x) := by
  change extend e (M.gate n ((extend e).symm (query U (M.control n) (extend e x)))) = _
  rw [perm_query,LinearIsometryEquiv.symm_apply_apply]
  rfl

theorem perm_run (e : D ≃ E) (M : Machine A E) (U : Gate D) (q : ℕ) :
    run (transfer e M).start (layer (transfer e M) U) q =
      extend e (run M.start (layer M (lifts e U)) q) := by
  induction q with
  | zero => rfl
  | succ n ih => rw [run,ih,perm_layer,run]

theorem perm_amp (e : D ≃ E) (M : Machine A E) (S : Set ℝ) (x : State A E) :
    (born (transfer e M).read).amp S (extend e x) = (born M.read).amp S x :=
  (extend e).norm_map (restrictOutput M.read S x)

theorem perm_success (e : D ≃ E) (M : Machine A E) (U : Gate D) (q : ℕ) (s ε : ℝ) :
    success (transfer e M) U q s ε ↔ success M (lifts e U) q s ε := by
  unfold success accurate
  rw [perm_run,perm_amp]

def origin (hn : 2 ≤ N) : Option (J N) ≃ Fin N :=
  (idx hn).symm.trans (Equiv.swap ((idx hn).symm none) ⟨0,by omega⟩)

theorem origin_none (hn : 2 ≤ N) : origin hn none = ⟨0,by omega⟩ := by
  simp [origin]

def square (hn : 2 ≤ N) : R N ≃ Full N N := (origin hn).prodCongr (origin hn)

theorem square_blank (hn : 2 ≤ N) :
    perm (square hn) (fullZero hn (by omega)) = zeroKet (J N) := by
  have he : square hn (none,none) = (⟨0,by omega⟩,⟨0,by omega⟩) :=
    Prod.ext (origin_none hn) (origin_none hn)
  unfold fullZero zeroKet
  rw [← he]
  ext p : 1
  change EuclideanSpace.single (square hn (none,none)) (1:ℂ) (square hn p) = _
  simp [EuclideanSpace.single, PiLp.single_apply]

theorem square_row (hn : 2 ≤ N) (U : Gate (R N)) (i : Option (J N)) :
    row (U (zeroKet (J N))) i =
      perm (origin hn) (row (lifts (square hn) U (fullZero hn (by omega))) (origin hn i)) := by
  have h := perm_branch (square hn) U .forward (fullZero hn (by omega))
  rw [square_blank] at h
  exact congrArg (fun x : Space (R N) => row x i) h

theorem square_purified (hn : 2 ≤ N) (U : Gate (R N)) (h : purified U) :
    fullPurified hn (by omega) (lifts (square hn) U) := by
  intro i j ne
  obtain ⟨i,rfl⟩ := (origin hn).surjective i
  obtain ⟨j,rfl⟩ := (origin hn).surjective j
  specialize h i j (fun q => ne (congrArg (origin hn) q))
  rw [square_row hn U i,square_row hn U j,LinearIsometryEquiv.inner_map_map] at h
  exact h

theorem square_entropy (hn : 2 ≤ N) (U : Gate (R N)) :
    fullEntropy hn (by omega) (lifts (square hn) U) = entropy U := by
  let f := fun i => ‖row (lifts (square hn) U (fullZero hn (by omega))) i‖^2
  have hf (i : Option (J N)) : weight U i = f (origin hn i) := by
    change _ = ‖row (lifts (square hn) U (fullZero hn (by omega))) (origin hn i)‖^2
    have hw : weight U i = ‖row (U (zeroKet (J N))) i‖^2 := by
      rw [EuclideanSpace.norm_sq_eq]
      rfl
    rw [hw,square_row hn U i,LinearIsometryEquiv.norm_map]
  unfold entropy
  simp_rw [hf]
  exact congrArg Neg.neg (Equiv.sum_comp (origin hn) (fun i => f i * log (f i))).symm

theorem squarePossible {q : ℕ} {ε : ℝ} (hn : 2 ≤ N) (M : Machine A (Full N N))
    (ok : ∀ U : Gate (Full N N), fullPurified hn (by omega) U →
      success M U q (fullEntropy hn (by omega) U) ε) : Circuit.possible N ε q := by
  apply possible (transfer (square hn) M)
  intro U h
  rw [perm_success, ← square_entropy hn U]
  exact ok _ (square_purified hn U h)

end Abilitesophi.Bridge
