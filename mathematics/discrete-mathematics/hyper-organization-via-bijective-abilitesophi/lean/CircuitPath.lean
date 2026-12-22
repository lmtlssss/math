import CircuitPlane
import Truncated

/-! Operator perturbation bounds and the exact bridge between finite unitary
circuits and the list of layers used by the truncation argument. -/
noncomputable section
namespace Abilitesophi.Path
open Circuit Dilution Truncated Real Finset
open scoped InnerProductSpace ComplexConjugate
variable {D A X : Type} [Fintype D] [Fintype A]

theorem idle (P : Plane D) (u : Space D) :
    P.unitary 0 le_rfl zero_le_one u = u := by
  change P.op _ _ u = _
  simp [Plane.op,Plane.off]

def radius (t : ℝ) := √(2*(1-√(1-t)))

theorem moved {t : ℝ} (ht : 0 ≤ t) (_ht' : t ≤ 1) :
    radius t ^ 2 = 2*(1-√(1-t)) := by
  have hc : √(1-t) ≤ 1 := by
    simpa using Real.sqrt_le_sqrt (show 1-t ≤ 1 by linarith)
  rw [radius,sq_sqrt (by linarith)]

theorem near (P : Plane D) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    Circuit.close (P.unitary t ht ht') (LinearIsometryEquiv.refl ℂ _) (radius t^2) := by
  intro u
  have h := P.perturb t 0 ht ht' le_rfl zero_le_one u
  have eq : Heavy.chordSq t 0 = radius t ^ 2 := by
    rw [moved ht ht', Heavy.chordSq, sub_zero, sqrt_one, sqrt_zero,zero_sub,neg_sq,sq_sqrt ht]
    nlinarith [sq_sqrt (sub_nonneg.mpr ht')]
  rw [idle, eq] at h
  exact h

theorem query_sub (U : Gate D) (m : A → Mode) (x y : State A D) :
    query U m (x-y) = query U m x - query U m y := by
  ext p
  have e : row (x-y) p.1 = row x p.1 - row y p.1 := rfl
  simp only [query, WithLp.ofLp_toLp, e, map_sub]
  rfl

theorem layer_sub (U : Gate D) (M : Machine A D) (n : ℕ) (x y : State A D) :
    layer M U n (x-y) = layer M U n x - layer M U n y := by
  rw [layer,query_sub,map_sub]
  rfl

def baseU (D : Type) [Fintype D] : Gate D := LinearIsometryEquiv.refl ℂ _

def point (M : Machine A D) (n : ℕ) (U : Gate D) : Step (State A D) where
  base := layer M (baseU D) n
  diff x := layer M U n x - layer M (baseU D) n x

theorem point_good (M : Machine A D) (n : ℕ) {U : Gate D} {δ : ℝ}
    (hδ : 0 ≤ δ) (h : Circuit.close U (baseU D) (δ^2)) : Good δ (point M n U) := by
  refine ⟨?_,?_,?_⟩
  · intro x
    change ‖layer M (baseU D) n x + (layer M U n x - layer M (baseU D) n x)‖ ≤ ‖x‖
    rw [add_comm,sub_add_cancel,layer_norm]
  · intro x y
    exact (layer_delta M _ n x y).le
  · intro x y
    simp only [point,sub_sub_sub_comm (layer M U n x) (layer M (baseU D) n x),
      ← layer_sub]
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hδ (norm_nonneg _))).mp
    rw [layer,layer, ← map_sub,LinearIsometryEquiv.norm_map,mul_pow]
    exact query_close (sq_nonneg _) h _ _

def chain (M : Machine A D) (U : X → Gate D) : ℕ → List (X → Step (State A D))
  | 0 => []
  | q+1 => (fun x => point M q (U x)) :: chain M U q

theorem path_length (M : Machine A D) (U : X → Gate D) (q : ℕ) (x : X) :
    (path (chain M U q) x).length = q := by
  induction q with
  | zero => rfl
  | succ q ih => simp only [path,chain,List.map_cons,List.length_cons]; exact congrArg Nat.succ ih

theorem path_good (M : Machine A D) (U : X → Gate D) (δ : ℝ)
    (hδ : 0 ≤ δ) (h : ∀ x, Circuit.close (U x) (baseU D) (δ^2)) (q : ℕ) :
    ∀ x, ∀ g ∈ path (chain M U q) x, Good δ g := by
  induction q with
  | zero => simp [chain,path]
  | succ q ih =>
    intro x g hg
    simp only [chain,path,List.map_cons,List.mem_cons] at hg
    rcases hg with e|e
    · subst g
      exact point_good M q hδ (h x)
    · exact ih x g e

theorem path_run (M : Machine A D) (U : X → Gate D) (q : ℕ) (x : X) :
    run M.start (path (chain M U q) x) = Heavy.run M.start (layer M (U x)) q := by
  induction q with
  | zero => rfl
  | succ q ih =>
    rw [chain, path,List.map_cons,run,Heavy.run]
    simp only [point]
    rw [add_comm, sub_add_cancel]
    exact congrArg _ ih

end Abilitesophi.Path
