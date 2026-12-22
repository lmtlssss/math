import RowTable
import General
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-! A concrete trial uses one ordinary XOR call per amplification turn and
one final XOR to verify. The same answer qubit holds the phase ancilla and,
after a fixed basis change, the verification flag. -/
noncomputable section
namespace Abilitesophi.BitCalls
open Circuit RowTable Real Finset
open scoped InnerProductSpace

variable {Ω : Type} [Fintype Ω]

def flip (f : Ω → Bool) (z : Ω × Bool) := (z.1,z.2 ^^ f z.1)
def oracle (f : Ω → Bool) : Gate (Ω × Bool) :=
  Bridge.perm (Function.Involutive.toPerm (flip f) (by
    rintro ⟨i,b⟩
    simp [flip]))

theorem oracle_at (f : Ω → Bool) (x : Space (Ω × Bool)) (i : Ω) (b : Bool) :
    oracle f x (i,b) = x (i,b ^^ f i) := rfl

def d : ℝ := (√2)⁻¹
theorem d2 : d^2 = 1/2 := by
  rw [d,inv_pow,sq_sqrt (by norm_num),one_div]

theorem d2c : (d:ℂ)^2 = 1/2 := by rw [← Complex.ofReal_pow,d2]; norm_num

def signed (x : Ω → ℝ) : Space (Ω × Bool) :=
  WithLp.toLp 2 fun z => if z.2 then -((x z.1:ℂ)*d) else (x z.1:ℂ)*d

def phase (f : Ω → Bool) (x : Ω → ℝ) := fun i => if f i then -x i else x i

theorem kickback (f : Ω → Bool) (x : Ω → ℝ) :
    oracle f (signed x) = signed (phase f x) := by
  ext ⟨i,b⟩ : 1
  rw [oracle_at]
  cases h : f i <;> cases b <;> simp [signed,phase,h]

theorem signed_inner (v x : Ω → ℝ) :
    ⟪signed v,signed x⟫_ℂ = (↑(∑ i, v i * x i):ℂ) := by
  rw [PiLp.inner_apply,Fintype.sum_prod_type,Complex.ofReal_sum]
  apply sum_congr rfl
  intro i _
  simp [signed,RCLike.inner_apply]
  linear_combination (2 * (v i:ℂ) * (x i:ℂ)) * d2c

def uniform (Ω : Type) [Fintype Ω] : Ω → ℝ := fun _ => 1/√(Fintype.card Ω:ℝ)

theorem uniform_unit (h : 0 < Fintype.card Ω) :
    ‖signed (uniform Ω)‖ = 1 := by
  have hp : 0 < (Fintype.card Ω : ℝ) := by exact_mod_cast h
  have a : (∑ i, uniform Ω i * uniform Ω i) = 1 := by
    simp only [uniform,← sq,div_pow,one_pow,sq_sqrt hp.le,sum_const,card_univ,
      nsmul_eq_mul,mul_one_div,div_self hp.ne']
  have r := signed_inner (uniform Ω) (uniform Ω)
  rw [inner_self_eq_norm_sq_to_K,a] at r
  have e : ‖signed (uniform Ω)‖^2 = (1:ℝ) := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_pow]
    exact r
  nlinarith [norm_nonneg (signed (uniform Ω))]

/-- Reflection in the joint, input-independent uniform and sign state.
Its type includes complex linearity, normalization and invertibility. -/
def mirror (Ω : Type) [Fintype Ω] : Gate (Ω × Bool) :=
  Submodule.reflection (ℂ ∙ signed (uniform Ω))

theorem mirror_linear (c : ℂ) (x y : Space (Ω × Bool)) :
    mirror Ω (c • x + y) = c • mirror Ω x + mirror Ω y := by rw [map_add,map_smul]

theorem mirror_norm (x : Space (Ω × Bool)) : ‖mirror Ω x‖ = ‖x‖ :=
  (mirror Ω).norm_map x

theorem one_turn (f : Ω → Bool) (x : Ω → ℝ) (h : 0 < Fintype.card Ω) :
    mirror Ω (oracle f (signed x)) = signed (Marked.turn f (uniform Ω) x) := by
  rw [kickback,mirror,Submodule.reflection_singleton_apply,uniform_unit h,signed_inner]
  ext ⟨i,b⟩ : 1
  cases b <;> simp [signed,Marked.turn,phase,two_smul] <;> ring

def changeBasis (x : Space (Ω × Bool)) : Space (Ω × Bool) :=
  WithLp.toLp 2 fun p =>
    if p.2 then -(x (p.1,false) + x (p.1,true)) * d
    else (x (p.1,false) - x (p.1,true)) * d

theorem basis_twice (x : Space (Ω × Bool)) : changeBasis (changeBasis x) = x := by
  ext ⟨i,b⟩ : 1
  cases b <;> simp [changeBasis]
  · linear_combination (2 * x (i,false)) * d2c
  · linear_combination (2 * x (i,true)) * d2c

theorem basis_norm (x : Space (Ω × Bool)) : ‖changeBasis x‖ = ‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq x,Fintype.sum_prod_type,
    Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  simp only [Fintype.sum_bool]
  change ‖-(x (i,false) + x (i,true)) * (d:ℂ)‖^2 +
    ‖(x (i,false) - x (i,true)) * (d:ℂ)‖^2 = _
  simp only [norm_mul,norm_neg,mul_pow,Complex.norm_real,
    Real.norm_eq_abs,sq_abs,d2]
  linarith [parallelogram_law_with_norm ℂ (x (i,false)) (x (i,true))]

def reset (Ω : Type) [Fintype Ω] : Gate (Ω × Bool) where
  toFun := changeBasis
  invFun := changeBasis
  left_inv := basis_twice
  right_inv := basis_twice
  map_add' x y := by
    ext ⟨i,b⟩ : 1
    cases b <;> simp [changeBasis] <;> ring
  map_smul' c x := by
    ext ⟨i,b⟩ : 1
    cases b <;> simp [changeBasis] <;> ring
  norm_map' := basis_norm

theorem reset_sign (x : Ω → ℝ) (i : Ω) (b : Bool) :
    reset Ω (signed x) (i,b) = if b then 0 else (x i:ℂ) := by
  change changeBasis (signed x) (i,b) = _
  cases b <;> simp [changeBasis,signed]
  linear_combination (2 * (x i:ℂ)) * d2c

/-- A fixed sequence of ordinary calls, with input-independent unitaries
immediately before and after each call. -/
inductive Plan (Ω : Type) [Fintype Ω]
  | start (x : Space (Ω × Bool))
  | ask (earlier : Plan Ω) (before after : Gate (Ω × Bool))

def Plan.calls : Plan Ω → ℕ
  | .start _ => 0
  | .ask a _ _ => a.calls + 1

def Plan.eval (U : Gate (Ω × Bool)) : Plan Ω → Space (Ω × Bool)
  | .start x => x
  | .ask a B A => A (U (B (a.eval U)))

def rounds (Ω : Type) [Fintype Ω] : ℕ → Plan Ω
  | 0 => .start (signed (uniform Ω))
  | q+1 => .ask (rounds Ω q) (LinearIsometryEquiv.refl ℂ _) (mirror Ω)

def trial (Ω : Type) [Fintype Ω] (q : ℕ) : Plan Ω :=
  .ask (rounds Ω q) (reset Ω) (LinearIsometryEquiv.refl ℂ _)

theorem calls (q : ℕ) : (trial Ω q).calls = q+1 := by
  have e : (rounds Ω q).calls = q := by
    induction q with
    | zero => rfl
    | succ q ih => rw [rounds,Plan.calls,ih]
  rw [trial,Plan.calls,e]

theorem agree (f : Ω → Bool) (h : 0 < Fintype.card Ω) (q : ℕ) :
    (rounds Ω q).eval (oracle f) = signed (Marked.run f (uniform Ω) q) := by
  induction q with
  | zero => rfl
  | succ q ih =>
    change mirror Ω (oracle f ((rounds Ω q).eval (oracle f))) = _
    rw [ih,one_turn f _ h]
    rfl

theorem normalized (U : Gate (Ω × Bool)) (h : 0 < Fintype.card Ω) (q : ℕ) :
    ‖(trial Ω q).eval U‖ = 1 := by
  have e : ‖(rounds Ω q).eval U‖ = 1 := by
    induction q with
    | zero => exact uniform_unit h
    | succ q ih => simp only [rounds,Plan.eval,LinearIsometryEquiv.norm_map,ih]
  simp only [trial,Plan.eval,LinearIsometryEquiv.norm_map,e]

theorem flagged (f : Ω → Bool) (h : 0 < Fintype.card Ω) (q : ℕ) (i : Ω) (b : Bool) :
    (trial Ω q).eval (oracle f) (i,b) =
      if f i = b then (Marked.run f (uniform Ω) q i:ℂ) else 0 := by
  change oracle f (reset Ω ((rounds Ω q).eval (oracle f))) (i,b) = _
  rw [agree f h,oracle_at,reset_sign]
  cases f i <;> cases b <;> simp

variable {N : ℕ}

def detected (f : Table N → Bool) (q : ℕ) (i : Fin N) :=
  ∑ j ∈ univ.filter (fun j : Table N => j.1 = i),
    ‖(trial (Table N) q).eval (oracle f) (j,true)‖^2

def missed (f : Table N → Bool) (q : ℕ) :=
  ∑ j, ‖(trial (Table N) q).eval (oracle f) (j,false)‖^2

theorem row (f : Table N → Bool) (h : 0 < N) (q : ℕ) (i : Fin N) :
    detected f q i = ∑ j ∈ hits f i,
      (Marked.run f (uniform (Table N)) q j)^2 := by
  have H : 0 < Fintype.card (Table N) := by simp [Table,h]
  unfold detected hits
  rw [filter_filter,sum_filter,sum_filter]
  apply sum_congr rfl
  intro j _
  rw [flagged f H]
  by_cases a : j.1 = i <;> cases b : f j <;>
    simp [a,Complex.norm_real,Real.norm_eq_abs,sq_abs]

theorem total (f : Table N → Bool) (h : 0 < N) (q : ℕ) :
    (∑ i, detected f q i) + missed f q = 1 := by
  have H : 0 < Fintype.card (Table N) := by simp [Table,h]
  have e := EuclideanSpace.norm_sq_eq ((trial (Table N) q).eval (oracle f))
  rw [normalized _ H,one_pow,Fintype.sum_prod_type] at e
  simp only [Fintype.sum_bool,sum_add_distrib] at e
  unfold detected missed
  rw [sum_fiberwise]
  exact e.symm

/-- At most n independent verified trials. Each miss consumes one trial
without contributing a row. A depleted budget returns failure. -/
def repeatTrial (f : Table N → Bool) (q : ℕ) :
    ℕ → ℕ → (List (Fin N) → ℝ) → ℝ
  | _,0,F => F []
  | 0,_+1,_ => 0
  | n+1,l+1,F =>
    (∑ i, detected f q i * repeatTrial f q n l (fun xs => F (i::xs))) +
    missed f q * repeatTrial f q n (l+1) F

theorem restart (f : Table N → Bool) (h : 0 < N) (q : ℕ) (p : ℝ)
    (hr : ∀ i, 0 ≤ rowLaw f i) (hs : ∑ i, rowLaw f i = 1)
    (hit : ∀ i, detected f q i = p * rowLaw f i)
    (n l : ℕ) (F : List (Fin N) → ℝ) :
    repeatTrial f q n l F =
      Retry.collect (Concentration.weighted (rowLaw f) hr hs) p n l F := by
  have fail : missed f q = 1-p := by
    have e := total f h q
    simp_rw [hit,← mul_sum,hs,mul_one] at e
    linarith
  induction n generalizing l F with
  | zero => cases l <;> rfl
  | succ n ih =>
    cases l with
    | zero => rfl
    | succ l =>
      rw [repeatTrial,Retry.collect,fail]
      simp_rw [hit,ih,mul_assoc,← mul_sum]
      rfl

theorem experiment (c t : ℝ) (hc : 0 < c) (ht : 0 < t) :
    ∃ (C : ℕ) (K : ℝ) (N₀ : ℕ), 0 < C ∧ 0 < K ∧
    ∀ N : ℕ, N₀ ≤ N →
    let q := Marked.chosen (t / (N:ℝ)^2)
    let l := C*N
    ∀ f : Table N → Bool, (Marked.count f true:ℝ) = t*N →
    (↑(12*l*(trial (Table N) q).calls:ℕ):ℝ) ≤ K*(N:ℝ)^2 ∧
    (2:ℝ)/3 ≤ repeatTrial f q (12*l) l (good f c l) := by
  obtain ⟨C,K,N₀,cp,kp,run⟩ := RowTable.experiment c t hc ht
  refine ⟨C,K,max N₀ 1,cp,kp,?_⟩
  intro N hn q l f promise
  have Np : 0 < N := (le_max_right N₀ 1).trans hn
  obtain ⟨price,p,hr,hs,_,_,hits',success⟩ :=
    run N ((le_max_left N₀ 1).trans hn) f promise
  have hit (i : Fin N) : detected f q i = p * rowLaw f i :=
    (row f Np q i).trans (hits' i)
  constructor
  · rw [calls]
    push_cast
    exact price
  · rw [restart f Np q p hr hs hit]
    exact success

end Abilitesophi.BitCalls
