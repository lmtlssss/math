import Circuit
import Mathlib.Tactic.Module
/-! A concrete two-plane unitary on any finite complex space. -/
noncomputable section
namespace Abilitesophi.Circuit
open Heavy Real Finset
open scoped InnerProductSpace ComplexConjugate
variable {D : Type} [Fintype D]

structure Plane (D : Type) [Fintype D] where
  x : EuclideanSpace ℂ D
  y : EuclideanSpace ℂ D
  xx : ⟪x,x⟫_ℂ = 1
  yy : ⟪y,y⟫_ℂ = 1
  xy : ⟪x,y⟫_ℂ = 0

namespace Plane
variable (P : Plane D)
abbrev V (D : Type) [Fintype D] := EuclideanSpace ℂ D
def spanPair (a b : ℂ) : V D := a • P.x + b • P.y
def off (u : V D) : V D := u - P.spanPair ⟪P.x,u⟫_ℂ ⟪P.y,u⟫_ℂ

theorem yx : ⟪P.y,P.x⟫_ℂ = 0 := by
  rw [← inner_conj_symm,P.xy,map_zero]

theorem perp (u v : V D) (hu : ⟪u,v⟫_ℂ = 0) :
    ‖u+v‖^2 = ‖u‖^2 + ‖v‖^2 := by
  simpa only [sq] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero u v hu

theorem pair_norm (a b : ℂ) : ‖P.spanPair a b‖^2 = ‖a‖^2 + ‖b‖^2 := by
  have hx : ‖P.x‖^2 = 1 := by
    rw [@InnerProductSpace.norm_sq_eq_re_inner ℂ,P.xx]; simp
  have hy : ‖P.y‖^2 = 1 := by
    rw [@InnerProductSpace.norm_sq_eq_re_inner ℂ,P.yy]; simp
  have hor : ⟪a • P.x,b • P.y⟫_ℂ = 0 := by simp [inner_smul_left,inner_smul_right,P.xy]
  rw [spanPair, perp _ _ hor]
  simp only [norm_smul,mul_pow,hx,hy,mul_one]

theorem off_orth (u : V D) (a b : ℂ) : ⟪P.spanPair a b,P.off u⟫_ℂ = 0 := by
  have hx : ⟪P.x,P.off u⟫_ℂ = 0 := by
    simp only [off,spanPair,inner_add_right,inner_smul_right,inner_sub_right,P.xx,P.xy,mul_one,mul_zero,add_zero,sub_self]
  have hy : ⟪P.y,P.off u⟫_ℂ = 0 := by
    simp only [off,spanPair,inner_add_right,inner_smul_right,inner_sub_right,P.yy,P.yx,mul_one,mul_zero,zero_add,sub_self]
  simp [spanPair,inner_add_left,inner_smul_left,hx,hy]

theorem decompose (u : V D) :
    ‖u‖^2 = (‖⟪P.x,u⟫_ℂ‖^2 + ‖⟪P.y,u⟫_ℂ‖^2) + ‖P.off u‖^2 := by
  have h := perp _ _
    (P.off_orth u ⟪P.x,u⟫_ℂ ⟪P.y,u⟫_ℂ)
  rw [P.pair_norm] at h
  conv_lhs at h => rw [off, add_comm, sub_add_cancel]
  exact h

theorem complex_plane (c s : ℝ) (a b : ℂ) :
    ‖(c:ℂ)*a - s*b‖^2 + ‖(s:ℂ)*a + c*b‖^2 =
    (c^2+s^2)*(‖a‖^2+‖b‖^2) := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re,
    Complex.sub_im,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im]
  ring

def op (c s : ℝ) : V D →ₗ[ℂ] V D where
  toFun u := P.spanPair (c*⟪P.x,u⟫_ℂ - s*⟪P.y,u⟫_ℂ)
    (s*⟪P.x,u⟫_ℂ + c*⟪P.y,u⟫_ℂ) + P.off u
  map_add' u v := by
    simp only [spanPair,off,inner_add_right]
    module
  map_smul' k u := by
    simp only [spanPair,off,inner_smul_right,RingHom.id_apply]
    module

theorem op_norm (c s : ℝ) (unit : c^2+s^2=1) (u : V D) :
    ‖P.op c s u‖ = ‖u‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  change ‖P.spanPair _ _ + P.off u‖^2 = _
  rw [perp _ _ (P.off_orth u _ _),
      P.pair_norm,complex_plane,unit,one_mul,P.decompose u]

def unitary (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) : V D ≃ₗᵢ[ℂ] V D :=
  let L : V D →ₗᵢ[ℂ] V D :=
    { toLinearMap := P.op (√(1-t)) (√t)
      norm_map' := P.op_norm _ _ (by rw [sq_sqrt (sub_nonneg.mpr ht'),sq_sqrt ht]; ring) }
  L.toLinearIsometryEquiv rfl

theorem column (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    P.unitary t ht ht' P.x = P.spanPair ((√(1-t)):ℂ) ((√t):ℂ) := by
  change P.op _ _ P.x = _
  simp only [op, LinearMap.coe_mk, AddHom.coe_mk,off,P.xx,P.yx]
  simp [spanPair]

theorem perturb (t s : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) (hs : 0 ≤ s) (hs' : s ≤ 1)
    (u : V D) :
    ‖P.unitary t ht ht' u - P.unitary s hs hs' u‖^2 ≤ chordSq t s * ‖u‖^2 := by
  let a := ⟪P.x,u⟫_ℂ
  let b := ⟪P.y,u⟫_ℂ
  let c := √(1-s) - √(1-t)
  let d := √s - √t
  have dif : P.unitary s hs hs' u - P.unitary t ht ht' u =
      P.spanPair (c*a - d*b) (d*a + c*b) := by
    change P.op _ _ u - P.op _ _ u = _
    simp only [op, LinearMap.coe_mk, AddHom.coe_mk,c,d,a,b,Complex.ofReal_sub,spanPair]
    module
  rw [norm_sub_rev, dif, P.pair_norm, complex_plane]
  exact mul_le_mul_of_nonneg_left (show ‖a‖^2 + ‖b‖^2 ≤ ‖u‖^2 from by
    rw [P.decompose u]
    exact le_add_of_nonneg_right (sq_nonneg _)) (by positivity)
end Plane
end Abilitesophi.Circuit

end
/-! The number of queried labels is card J + 1. The empty option denotes the
distinguished label. Both registers have the same label alphabet. -/
noncomputable section
namespace Abilitesophi.Circuit
open Heavy Real Finset
open scoped InnerProductSpace
variable {J A : Type} [Fintype J] [DecidableEq J] [Fintype A]

abbrev Reg (J : Type) := Option J × Option J

def zeroKet (J : Type) [Fintype J] [DecidableEq J] : Space (Reg J) :=
  EuclideanSpace.single (none,none) 1

def flat (J : Type) [Fintype J] [DecidableEq J] : Space (Reg J) :=
  WithLp.toLp 2 (fun p => match p.1 with
    | none => 0
    | some i => if p.2 = some i then ((√((Fintype.card J : ℝ)))⁻¹:ℝ) else 0)

theorem zero_norm : ‖zeroKet J‖ = 1 := by simp [zeroKet,PiLp.norm_single]

theorem zero_flat : ⟪zeroKet J,flat J⟫_ℂ = 0 := by
  rw [zeroKet, EuclideanSpace.inner_single_left]
  simp [flat]

theorem flat_norm (h : 0 < Fintype.card J) : ‖flat J‖^2 = 1 := by
  have hp : 0 < (Fintype.card J : ℝ) := by exact_mod_cast h
  rw [EuclideanSpace.norm_sq_eq,Fintype.sum_prod_type,Fintype.sum_option]
  simp [flat,Fintype.sum_option]
  have sq (i : J) : (∑ j : J, ‖if j = i then ((↑√(Fintype.card J : ℝ) : ℂ))⁻¹ else 0‖^2) =
      (Fintype.card J : ℝ)⁻¹ := by
    rw [Finset.sum_eq_single i]
    · simp [Complex.norm_real,Real.norm_eq_abs,sq_abs,inv_pow,sq_sqrt hp.le]
    · intro j _ hji
      simp [hji]
    · simp
  simp_rw [sq, sum_const, card_univ, nsmul_eq_mul, mul_inv_cancel₀ hp.ne']

def chosen (h : 0 < Fintype.card J) : Plane (Reg J) where
  x := zeroKet J
  y := flat J
  xx := by rw [inner_self_eq_norm_sq_to_K,zero_norm]; simp
  yy := by
    have hz : ‖flat J‖ = 1 := (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
      (by rw [flat_norm h, one_pow])
    rw [inner_self_eq_norm_sq_to_K, hz]
    simp
  xy := zero_flat

def oracle (h : 0 < Fintype.card J) (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    Gate (Reg J) := (chosen h).unitary t ht ht'

def diagonal (U : Gate (Reg J)) : Prop :=
  ∀ i j, i ≠ j → U (zeroKet J) (i,j) = 0

def weight (U : Gate (Reg J)) (i : Option J) :=
  ∑ j, ‖U (zeroKet J) (i,j)‖^2

theorem normalized (U : Gate (Reg J)) : ∑ i, weight U i = 1 := by
  have h := EuclideanSpace.norm_sq_eq (U (zeroKet J))
  rw [Fintype.sum_prod_type,LinearIsometryEquiv.norm_map,zero_norm,one_pow] at h
  exact h.symm

def entropy (U : Gate (Reg J)) := -∑ i, weight U i * log (weight U i)

variable (h : 0 < Fintype.card J) (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1)
theorem prepared :
    oracle h t ht ht' (zeroKet J) =
      (↑(√(1-t)) : ℂ) • zeroKet J + (↑(√t) : ℂ) • flat J :=
  (chosen h).column t ht ht'

theorem legal : diagonal (oracle h t ht ht') := by
  intro i j ne
  rw [prepared]
  cases i with
  | none =>
    have e : j ≠ none := Ne.symm ne
    simp [zeroKet,flat,e]
  | some i =>
    simp [zeroKet,flat,Ne.symm ne]

theorem diagonal_weight (U : Gate (Reg J)) (hd : diagonal U) (i : Option J) :
    weight U i = ‖U (zeroKet J) (i,i)‖^2 := by
  unfold weight
  rw [Finset.sum_eq_single i]
  · intro j _ hj
    rw [hd i j (Ne.symm hj)]
    simp
  · simp

theorem first_mass : weight (oracle h t ht ht') none = 1-t := by
  rw [diagonal_weight _ (legal h t ht ht'), prepared]
  simp [flat,zeroKet,Complex.norm_real,
    Real.norm_eq_abs, sq_abs, sq_sqrt (sub_nonneg.mpr ht')]

theorem other_mass (i : J) :
    weight (oracle h t ht ht') (some i) = t/Fintype.card J := by
  have hp : 0 < (Fintype.card J : ℝ) := by exact_mod_cast h
  rw [diagonal_weight _ (legal h t ht ht'), prepared]
  simp [flat,zeroKet,Complex.norm_real,
    Real.norm_eq_abs, mul_pow, sq_abs, sq_sqrt ht, inv_pow,sq_sqrt hp.le,div_eq_mul_inv]

theorem price (pos : 0 < t) : entropy (oracle h t ht ht') =
    S ((Fintype.card J : ℝ) + 1) t := by
  have hp : (1:ℝ) ≤ Fintype.card J := by exact_mod_cast Nat.succ_le_of_lt h
  rw [entropy,Fintype.sum_option,first_mass, ← mass_formula (by linarith) pos]
  simp_rw [other_mass,Finset.sum_const,card_univ,nsmul_eq_mul,add_sub_cancel_right]
  ring

/-- Accuracy at every canonical diagonal purification suffices for the lower bound.
Control, workspace, the intervening unitaries, the input and output basis are arbitrary. -/
theorem heavy_purified {ε : ℝ} (he : 0 < ε) (he' : ε ≤ 1/32)
    (M : Machine A (Reg J)) (q : ℕ) (hn : 0 < Fintype.card J)
    (correct : ∀ U : Gate (Reg J), diagonal U → success M U q (entropy U) ε) :
    log ((Fintype.card J : ℝ)+1) / log 2 ≤ 60 * q * ε := by
  let N := (Fintype.card J : ℝ)+1
  have hn' : 2 ≤ N := by
    have : (1 : ℝ) ≤ Fintype.card J := by exact_mod_cast Nat.succ_le_of_lt hn
    unfold N
    linarith
  have hl := log_pos (by norm_num : (1:ℝ) < 2)
  have ho := offset_spec hn' (mul_pos he hl) (by nlinarith)
  let s := 1/4 + offset N (ε*log 2)
  have sp : 0 < s := by unfold s; linarith [ho.1]
  have su : s ≤ 1 := by unfold s; linarith [ho.2.1]
  have tp : (0:ℝ) < 1/4 := by norm_num
  have tu : (1:ℝ)/4 ≤ 1 := by norm_num
  have low := correct _ (legal hn (1/4) tp.le tu)
  have high := correct _ (legal hn s sp.le su)
  rw [price hn _ _ _ tp] at low
  rw [price hn _ _ _ sp] at high
  exact circuit_bound hn' he he' M
    ((chosen hn).perturb (1/4) s tp.le tu sp.le su) q low high

def purified (U : Gate (Reg J)) : Prop :=
  ∀ i j, i ≠ j → ⟪row (U (zeroKet J)) i, row (U (zeroKet J)) j⟫_ℂ = 0

theorem diagonal_purified {U : Gate (Reg J)} (hd : diagonal U) : purified U := by
  intro i j ne
  rw [PiLp.inner_apply]
  apply Finset.sum_eq_zero
  intro k _
  change ⟪U (zeroKet J) (i,k), U (zeroKet J) (j,k)⟫_ℂ = 0
  by_cases h' : i = k
  · subst k
    rw [hd j i (Ne.symm ne), inner_zero_right]
  · rw [hd i k h', inner_zero_left]

/-- Every fixed-budget estimator valid on all purified preparations must pay the
heavy-mass term. The layer structure permits coherent controls in the workspace. -/
theorem lower {ε : ℝ} (he : 0 < ε) (he' : ε ≤ 1/32)
    (M : Machine A (Reg J)) (q : ℕ) (hn : 0 < Fintype.card J)
    (correct : ∀ U : Gate (Reg J), purified U → success M U q (entropy U) ε) :
    log ((Fintype.card J : ℝ)+1) / log 2 ≤ 60 * q * ε :=
  heavy_purified he he' M q hn (fun U hd => correct U (diagonal_purified hd))

/-- A fixed-budget estimation task on the minimal square register. Any geometry
allowing all finite auxiliary dimensions must in particular solve this task. -/
def possible (N : ℕ) (ε : ℝ) (q : ℕ) : Prop :=
  ∃ (d : ℕ) (M : Machine (Fin d) (Reg (Fin (N-1)))),
    ∀ U : Gate (Reg (Fin (N-1))), purified U → success M U q (entropy U) ε

theorem necessary {N q : ℕ} {ε : ℝ} (hn : 2 ≤ N) (he : 0 < ε) (hs : ε ≤ 1/32)
    (ok : possible N ε q) : log N / log 2 ≤ 60 * q * ε := by
  obtain ⟨d,M,correct⟩ := ok
  have hp : 0 < Fintype.card (Fin (N-1)) := by rw [Fintype.card_fin]; omega
  have hN : (Fintype.card (Fin (N-1)) : ℝ) + 1 = N := by
    rw [Fintype.card_fin, Nat.cast_sub (by omega : 1 ≤ N),Nat.cast_one,sub_add_cancel]
  have claim := lower he hs M q hp correct
  rw [hN] at claim
  exact claim

open scoped Classical in
def leastCost (N : ℕ) (ε : ℝ) (ok : ∃ q, possible N ε q) : ℕ := Nat.find ok

theorem leastCost_lower {N : ℕ} {ε : ℝ} (hn : 2 ≤ N) (he : 0 < ε)
    (hs : ε ≤ 1/32) (ok : ∃ q, possible N ε q) :
    log N / log 2 ≤ 60 * leastCost N ε ok * ε := by
  classical
  exact necessary hn he hs (Nat.find_spec ok)

end Abilitesophi.Circuit
