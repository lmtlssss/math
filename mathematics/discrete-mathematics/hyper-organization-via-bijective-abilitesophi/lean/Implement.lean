import Bank
import Born
import CircuitPlane

noncomputable section
namespace Abilitesophi.Pack
open Conversion Relative Circuit Finset Real Heavy
variable {Q L : Type} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q]
  [Fintype L] [DecidableEq L] {m : ℕ}
abbrev Mem (D : Device Q m) := (Fin D.T × Fin m) ⊕ (D.K ⊕ D.K)
abbrev SpaceB (D : Device Q m) := Bank (Dial.Register m) (ArraySpace D.K Q) D.T

variable (D : Device Q m) (e : Circuit.Space L ≃ₗᵢ[ℂ] Q) (z : L)

def slot (x : SpaceB D) : Mem D → Circuit.Space L
 | .inl p => EuclideanSpace.single z (x.ofLp.1 p.1 p.2)
 | .inr (.inl k) => e.symm (x.ofLp.2.ofLp.1 k)
 | .inr (.inr k) => e.symm (x.ofLp.2.ofLp.2 k)

def bundle (x : SpaceB D) : State (Mem D) L :=
  WithLp.toLp 2 (fun p => slot D e z x p.1 p.2)

theorem bundle_norm (x : SpaceB D) : ‖bundle D e z x‖ = ‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [row_norm]
  change (∑ i, ‖slot D e z x i‖^2) = _
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type,Fintype.sum_prod_type,
    WithLp.prod_norm_sq_eq_of_L2,WithLp.prod_norm_sq_eq_of_L2]
  simp only [slot,PiLp.norm_single,LinearIsometryEquiv.norm_map]
  simp only [PiLp.norm_sq_eq_of_L2]
  rfl

def inc : SpaceB D →ₗᵢ[ℂ] State (Mem D) L where
  toFun := bundle D e z
  norm_map' := bundle_norm D e z
  map_add' x y := by
    ext ⟨i,j⟩ : 1
    rcases i with p|k|k
    · by_cases h : j = z <;> simp [bundle,slot,EuclideanSpace.single,h]
    · simp [bundle,slot]
    · simp [bundle,slot]
  map_smul' a x := by
    ext ⟨i,j⟩ : 1
    rcases i with p|k|k
    · by_cases h : j = z <;> simp [bundle,slot,EuclideanSpace.single,h]
    · simp [bundle,slot]
    · simp [bundle,slot]

def control : Mem D → Mode
 | .inl _ => .idle
 | .inr (.inl _) => .forward
 | .inr (.inr _) => .reverse

def lift (e : Circuit.Space L ≃ₗᵢ[ℂ] Q) (O : Gate L) := (e.symm.trans O).trans e

theorem packed_query (O : Gate L) (x : SpaceB D) :
    Circuit.query O (control D) (inc D e z x) =
    inc D e z (pair x.ofLp.1 (ask (useGate D (lift e O)) x.ofLp.2) : SpaceB D) := by
  ext ⟨i,j⟩ : 1
  have rows (i) : row (inc D e z x) i = slot D e z x i := rfl
  change branch O (control D i) (row (inc D e z x) i) j =
    slot D e z (pair x.ofLp.1 (ask (useGate D (lift e O)) x.ofLp.2)) i j
  rw [rows]
  rcases i with p|k|k
  · rfl
  · change O (e.symm _) j = e.symm (e (O (e.symm _))) j
    rw [e.symm_apply_apply]
    rfl
  · change O.symm (e.symm _) j = e.symm (e (O.symm (e.symm _))) j
    rw [e.symm_apply_apply]
    rfl

theorem extend_gate (U : SpaceB D ≃ₗᵢ[ℂ] SpaceB D) :
    ∃ G : Gate (Mem D × L), ∀ x, G (inc D e z x) = inc D e z (U x) := by
  let i := inc D e z
  let g := i.comp (i.equivRange.symm.trans U).toLinearIsometry
  refine ⟨g.extend.toLinearIsometryEquiv rfl, fun x => ?_⟩
  change g.extend (i.equivRange x : State (Mem D) L) = i (U x)
  rw [LinearIsometry.extend_apply]
  change i (U (i.equivRange.symm (i.equivRange x))) = _
  rw [i.equivRange.symm_apply_apply]

def dial (A : ℝ) : Mem D × L → ℝ
 | (.inl p, _) => Dial.estimate m A p.2.val
 | (.inr _, _) => 0

theorem read_lower (A : ℝ) (B : Set ℝ) [DecidablePred (· ∈ B)] (x : SpaceB D) :
    (∑ k ∈ univ.filter (fun k : Fin m => Dial.estimate m A k.val ∈ B),
       ∑ j : Fin D.T, ‖x.ofLp.1 j k‖^2) ≤
      (born (dial (L:=L) D A)).amp B (inc D e z x) ^ 2 := by
  classical
  change _ ≤ ‖restrictOutput (dial D A) B (inc D e z x)‖^2
  rw [row_norm, Fintype.sum_sum_type]
  refine le_trans ?_ (le_add_of_nonneg_right (sum_nonneg fun _ _ => sq_nonneg _))
  rw [Fintype.sum_prod_type,sum_comm]
  apply sum_le_sum
  intro j _
  rw [sum_filter]
  apply sum_le_sum
  intro k _
  by_cases h : Dial.estimate m A k.val ∈ B
  · rw [ite_eq_left h]
    have r : row (restrictOutput (dial D A) B (inc D e z x)) (.inl (j,k)) =
       EuclideanSpace.single z (x.ofLp.1 j k) := by
      ext p : 1
      simp [restrictOutput,row,dial,h,inc,bundle,slot]
    rw [r,PiLp.norm_single]
  · rw [ite_eq_right h]
    exact sq_nonneg _

theorem read_ok (A : ℝ) (hm : 0 < m) (w : Dial.Register m) (O : Q ≃ₗᵢ[ℂ] Q)
    (s : ℝ) {ε : ℝ}
    (h : (2:ℝ)/3 ≤ ∑ k ∈ (univ : Finset (Fin m)).filter
        (fun k => |Dial.estimate m A k.val / log 2 - s / log 2| ≤ ε),
        Relative.weight hm D w O k) :
    accurate (born (dial D A)) (inc D e z (normalized
      (bank D.T (fun i => Dial.unit hm (out D.U (useGate D O) w i))
        (aux D.U (useGate D O) w D.T)))) s (ε * log 2) := by
  classical
  let B := Set.Icc (s-ε*log 2) (s+ε*log 2)
  have f (k : Fin m) : (|Dial.estimate m A k.val / log 2 - s / log 2| ≤ ε) =
      (Dial.estimate m A k.val ∈ B) := by
    rw [← sub_div,abs_div,abs_of_pos (log_pos (by norm_num : (1:ℝ)<2)),
      div_le_iff₀ (log_pos (by norm_num : (1:ℝ)<2)),abs_le]
    apply propext
    rw [show B = Set.Icc (s - ε * log 2) (s + ε * log 2) by rfl, Set.mem_Icc]
    constructor <;> rintro ⟨a,b⟩ <;> constructor <;> linarith
  simp_rw [f] at h
  refine le_trans h (le_trans ?_ (read_lower D e z A B _))
  apply sum_le_sum
  intro k _
  unfold Relative.weight
  rw [← Fin.sum_univ_eq_sum_range, Finset.mul_sum]
  apply sum_le_sum
  intro j _
  let b := Dial.unit hm (out D.U (useGate D O) w j.val) k
  change (D.T:ℝ)⁻¹ * ‖b‖^2 ≤ ‖((√(D.T:ℝ) : ℂ)⁻¹) * b‖^2
  rw [norm_mul,norm_inv,Complex.norm_real, Real.norm_eq_abs,abs_of_nonneg (sqrt_nonneg _),
    mul_pow,inv_pow,sq_sqrt (by positivity)]
variable [FiniteDimensional ℂ Q]
include z in
theorem compile (A : ℝ) (hm : 0 < m) (w : Dial.Register m) (hw : ‖w‖ = 1)
    (s : Gate L → ℝ) {ε : ℝ}
    (ok : ∀ O, (2:ℝ)/3 ≤ ∑ k ∈ (univ : Finset (Fin m)).filter
        (fun k => |Dial.estimate m A k.val / log 2 - s O / log 2| ≤ ε),
        Relative.weight hm D w (lift e O) k) :
    ∃ M : Machine (Mem D) L, ∀ O, success M O (D.T+1) (s O) ε := by
  classical
  choose U hU using fun i => extend_gate D e z (turn D i)
  obtain ⟨F,hF⟩ := extend_gate D e z (fourier D hm)
  let M : Machine (Mem D) L :=
    { start := inc D e z (Relative.start D w)
      unit := by rw [LinearIsometry.norm_map, start_norm D w hw]
      control := fun j => if j < D.T then control D else fun _ => Mode.idle
      gate := fun j => if h : j < D.T then U ⟨j,h⟩ else F
      read := dial D A }
  refine ⟨M, fun O => ?_⟩
  have sim (j : ℕ) (hj : j ≤ D.T) : run M.start (layer M O) j =
      inc D e z (stage D w (lift e O) j) := by
    induction j with
    | zero => rw [stage_zero]; rfl
    | succ j ih =>
      have h : j < D.T := hj
      rw [run,ih h.le,layer]
      have h₁ : M.control j = control D := ite_eq_left h
      have h₂ : M.gate j = U ⟨j,h⟩ := dite_eq_left h
      rw [h₁,h₂,packed_query,hU]
      exact congrArg (inc D e z) (stage_succ D w (lift e O) ⟨j,h⟩)
  have h₁ (x) : Circuit.query O (M.control D.T) x = x := by
    have eq : M.control D.T = fun _ => Mode.idle := ite_eq_right (lt_irrefl _)
    rw [eq]
    rfl
  have h₂ : M.gate D.T = F := dite_eq_right (lt_irrefl _)
  rw [success,run,sim D.T le_rfl,layer,h₁,h₂,hF,fourier_end]
  exact read_ok D e z A hm w (lift e O) (s O) (ok O)

end Abilitesophi.Pack
