import Register

/-! Transport a machine along a finite change of ancilla basis labels.
The oracle action and all events of the final readout are preserved. -/
noncomputable section
namespace Abilitesophi.Bridge
open Circuit Heavy

variable {A B D : Type} [Fintype A] [Fintype B] [Fintype D]

def reindex (e : B ≃ A) : State A D ≃ₗᵢ[ℂ] State B D where
  toFun u := WithLp.toLp 2 (fun p => u (e p.1,p.2))
  invFun v := WithLp.toLp 2 (fun p => v (e.symm p.1,p.2))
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
    rw [row_norm,row_norm u]
    exact Equiv.sum_comp e (fun i => ‖row u i‖^2)

def move (e : B ≃ A) (M : Machine A D) : Machine B D where
  start := reindex e M.start
  unit := by rw [LinearIsometryEquiv.norm_map,M.unit]
  control n b := M.control n (e b)
  gate n := ((reindex e).symm.trans (M.gate n)).trans (reindex e)
  read p := M.read (e p.1,p.2)

theorem move_layer (e : B ≃ A) (M : Machine A D) (U : Gate D) (n : ℕ) (x : State A D) :
    layer (move e M) U n (reindex e x) = reindex e (layer M U n x) := by
  change reindex e (M.gate n ((reindex e).symm (reindex e (query U (M.control n) x)))) = _
  rw [LinearIsometryEquiv.symm_apply_apply]
  rfl

theorem move_run (e : B ≃ A) (M : Machine A D) (U : Gate D) (q : ℕ) :
    run (move e M).start (layer (move e M) U) q = reindex e (run M.start (layer M U) q) := by
  induction q with
  | zero => rfl
  | succ n ih => rw [run,ih,move_layer,run]

theorem move_amp (e : B ≃ A) (M : Machine A D) (S : Set ℝ) (x : State A D) :
    (born (move e M).read).amp S (reindex e x) = (born M.read).amp S x := by
  exact (reindex e).norm_map (restrictOutput M.read S x)

theorem move_success (e : B ≃ A) (M : Machine A D) (U : Gate D) (q : ℕ) (s ε : ℝ) :
    success (move e M) U q s ε ↔ success M U q s ε := by
  unfold success accurate
  rw [move_run,move_amp]

theorem possible {N q : ℕ} {ε : ℝ} (M : Machine A (R N))
    (ok : ∀ U : Gate (R N), purified U → success M U q (entropy U) ε) :
    Circuit.possible N ε q := by
  let e := (Fintype.equivFin A).symm
  exact ⟨Fintype.card A,move e M,fun U h => (move_success e M U q _ _).mpr (ok U h)⟩

end Abilitesophi.Bridge
