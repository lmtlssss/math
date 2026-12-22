import Heavy
import Mathlib.Analysis.InnerProductSpace.ProdL2

/-! Finite coherent-query circuits with arbitrary fixed interleaving unitaries,
ancilla-controlled forward/inverse/bypass, and a finite Born readout.
The lower bound only uses the subclass preparing canonical diagonal purifications. -/
noncomputable section
namespace Abilitesophi.Circuit
open Heavy Real Finset
open scoped InnerProductSpace ComplexConjugate

abbrev Space (D : Type) [Fintype D] := EuclideanSpace ℂ D
abbrev Gate (D : Type) [Fintype D] := Space D ≃ₗᵢ[ℂ] Space D
inductive Mode | idle | forward | reverse

variable {D A : Type} [Fintype D] [Fintype A]

def branch (U : Gate D) : Mode → Gate D
  | .idle => LinearIsometryEquiv.refl ℂ _
  | .forward => U
  | .reverse => U.symm

def close (U V : Gate D) (d : ℝ) :=
  ∀ x, ‖U x - V x‖^2 ≤ d * ‖x‖^2

theorem inverse_close {U V : Gate D} {d : ℝ} (h : close U V d) :
    close U.symm V.symm d := by
  intro x
  specialize h (V.symm x)
  rw [LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.norm_map] at h
  rw [← U.norm_map (U.symm x - V.symm x), map_sub, LinearIsometryEquiv.apply_symm_apply,
      norm_sub_rev]
  exact h

theorem branch_close {U V : Gate D} {d : ℝ} (hd : 0 ≤ d) (h : close U V d)
    (m : Mode) : close (branch U m) (branch V m) d := by
  cases m with
  | idle =>
    intro x
    simp only [branch, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow]
    positivity
  | forward => exact h
  | reverse => exact inverse_close h

abbrev State (A D : Type) [Fintype A] [Fintype D] := Space (A × D)
def row (x : State A D) (i : A) : Space D := WithLp.toLp 2 (fun j => x (i,j))

theorem row_norm (x : State A D) :
    ‖x‖^2 = ∑ i, ‖row x i‖^2 := by
  simp only [EuclideanSpace.norm_sq_eq,Fintype.sum_prod_type]
  rfl

theorem row_delta (x y : State A D) :
    ‖x-y‖^2 = ∑ i, ‖row x i-row y i‖^2 := by
  rw [row_norm]
  rfl

def query (U : Gate D) (m : A → Mode) (x : State A D) : State A D :=
  WithLp.toLp 2 (fun p => branch U (m p.1) (row x p.1) p.2)

theorem query_row (U : Gate D) (m : A → Mode) (x : State A D) (i : A) :
    row (query U m x) i = branch U (m i) (row x i) := rfl

theorem query_norm (U : Gate D) (m : A → Mode) (x : State A D) :
    ‖query U m x‖ = ‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [row_norm, row_norm x]
  simp only [query_row, LinearIsometryEquiv.norm_map]

theorem query_delta (U : Gate D) (m : A → Mode) (x y : State A D) :
    ‖query U m x - query U m y‖ = ‖x-y‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [row_delta, row_delta x y]
  simp only [query_row, ← map_sub, LinearIsometryEquiv.norm_map]

theorem query_close {U V : Gate D} {d : ℝ} (hd : 0 ≤ d) (h : close U V d)
    (m : A → Mode) (x : State A D) :
    ‖query U m x - query V m x‖^2 ≤ d * ‖x‖^2 := by
  rw [row_delta,row_norm x,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [query_row,query_row]
  exact branch_close hd h (m i) (row x i)

structure Machine (A D : Type) [Fintype A] [Fintype D] where
  start : State A D
  unit : ‖start‖ = 1
  control : ℕ → A → Mode
  gate : ℕ → Gate (A × D)
  read : A × D → ℝ

def layer (M : Machine A D) (U : Gate D) (n : ℕ) (x : State A D) :=
  M.gate n (query U (M.control n) x)

theorem layer_norm (M : Machine A D) (U : Gate D) (n : ℕ) (x : State A D) :
    ‖layer M U n x‖ = ‖x‖ := by rw [layer,LinearIsometryEquiv.norm_map,query_norm]

theorem layer_delta (M : Machine A D) (U : Gate D) (n : ℕ) (x y : State A D) :
    ‖layer M U n x - layer M U n y‖ = ‖x-y‖ := by
  rw [layer,layer,← map_sub,LinearIsometryEquiv.norm_map,query_delta]

theorem layer_close (M : Machine A D) {U V : Gate D} {d : ℝ} (hd : 0 ≤ d)
    (h : close U V d) (n : ℕ) (x : State A D) (hx : ‖x‖ ≤ 1) :
    ‖layer M U n x - layer M V n x‖^2 ≤ d := by
  rw [layer,layer,← map_sub,LinearIsometryEquiv.norm_map]
  exact (query_close hd h (M.control n) x).trans
    (mul_le_of_le_one_right hd (pow_le_one₀ (norm_nonneg _) hx))

def success (M : Machine A D) (U : Gate D) (q : ℕ) (s ε : ℝ) :=
  accurate (born M.read) (run M.start (layer M U) q) s (ε * log 2)

theorem rotates_of_bound {t s : ℝ} (hp : 0 < chordSq t s)
    {x y : State A D} (h : ‖x-y‖^2 ≤ chordSq t s) : rotates t s x y := by
  let a := ‖x-y‖^2 / chordSq t s
  have ha : 0 ≤ a := div_nonneg (sq_nonneg _) hp.le
  have ha' : a ≤ 1 := (div_le_iff₀ hp).mpr (by simpa using h)
  refine ⟨1, fun _ => √a, fun _ => 0, ?_, ?_⟩
  · simpa [sq_sqrt ha] using ha'
  · simp only [movement, plane_identity, sq_sqrt ha, zero_pow, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, add_zero, Finset.sum_const,
      card_univ, Fintype.card_fin, one_smul]
    exact (mul_div_cancel₀ _ hp.ne').symm

theorem circuit_bound {N ε : ℝ} (hn : 2 ≤ N) (he : 0 < ε) (he' : ε ≤ 1/32)
    (M : Machine A D) {U V : Gate D}
    (h : close U V (chordSq (1/4) (1/4 + offset N (ε*log 2)))) (q : ℕ)
    (u : success M U q (S N (1/4)) ε)
    (v : success M V q (S N (1/4 + offset N (ε*log 2))) ε) :
    log N / log 2 ≤ 60 * q * ε := by
  have hl := log_pos (by norm_num : (1:ℝ) < 2)
  have ho := (offset_spec hn (mul_pos he hl) (by nlinarith)).1
  have hp : 0 < chordSq (1/4) (1/4 + offset N (ε*log 2)) := by
    have hlt : √((1:ℝ)/4) < √(1/4 + offset N (ε*log 2)) :=
      Real.sqrt_lt_sqrt (by norm_num) (by linarith)
    unfold chordSq
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos (sub_pos.mpr hlt))
  exact heavy_bits hn he he' M.unit.le
    (fun n a b => (layer_delta M U n a b).le)
    (fun n x hx => (layer_norm M U n x).le.trans hx)
    (fun n x hx => (layer_norm M V n x).le.trans hx)
    (fun n x hx => rotates_of_bound hp (layer_close M hp.le h n x hx)) q M.read u v

end Abilitesophi.Circuit
