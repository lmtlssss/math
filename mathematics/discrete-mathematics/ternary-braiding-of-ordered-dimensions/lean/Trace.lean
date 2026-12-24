import Coin

/-!
# Intact state and partial trace

Survivors and discarded labels form arbitrary finite types. The position
group can be any finite additive group with unit step, in particular a ring
of sites. Taking a slice at each lost basis label and summing probabilities
implements the partial trace without any intermediate projections.
-/

noncomputable section
open Finset
namespace Thread

variable {ι κ α : Type}

/-- One contact site and one common direction. -/
def diagonal (ι : Type) (p : α × Bool) : (ι → α) × (ι → Bool) :=
  (fun _ => p.1, fun _ => p.2)

theorem diagonal_injective (ι α : Type) [Nonempty ι] :
    Function.Injective (diagonal (α := α) ι) := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  intro p q h
  exact Prod.ext (congrFun (congrArg Prod.fst h) i) (congrFun (congrArg Prod.snd h) i)

def uniformAmp (α : Type) [Fintype α] : ℂ :=
  (↑(Real.sqrt (2 * (Fintype.card α : ℝ))) : ℂ)⁻¹

theorem uniformAmp_sq (α : Type) [Fintype α] :
    ‖uniformAmp α‖ ^ 2 = (2 * (Fintype.card α : ℝ))⁻¹ := by
  rw [uniformAmp, norm_inv, inv_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    Real.sq_sqrt (by positivity)]

open Classical in
def intact (ι α : Type) [Fintype α] (x : ι → α) (c : ι → Bool) : ℂ :=
  if (x,c) ∈ Set.range (diagonal ι) then uniformAmp α else 0

variable [Fintype ι] [Fintype κ] [Fintype α]
variable [DecidableEq ι] [DecidableEq κ] [DecidableEq α]

theorem intact_norm (ι α : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [Fintype α] [DecidableEq α] [Nonempty α] :
    (∑ p : (ι → α) × (ι → Bool), ‖intact ι α p.1 p.2‖ ^ 2) = 1 := by
  have h := Fintype.sum_of_injective (diagonal (α := α) ι) (diagonal_injective ι α)
    (fun _ => ‖uniformAmp α‖^2)
    (fun p => ‖intact ι α p.1 p.2‖^2)
    (fun p hp => by simp [intact, hp])
    (fun p => by simp [intact])
  rw [← h, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_bool,
    nsmul_eq_mul, uniformAmp_sq]
  push_cast
  rw [mul_comm (Fintype.card α : ℝ), mul_inv_cancel₀ (by positivity)]

theorem intact_coin {n : ℕ} (hn : 3 ≤ n) (hcard : Fintype.card ι = n) (x : ι → α) :
    coin n 1 x (intact ι α x) = intact ι α x := by
  by_cases hx : ∃ a, x = fun _ => a
  · obtain ⟨a,rfl⟩ := hx
    apply coin_plus hn hcard a
    · intro c hc
      have hm : ((fun _ : ι => a), c) ∉ Set.range (diagonal ι) := by
        rintro ⟨⟨_,b⟩,h⟩
        have he : (fun _ : ι => b) = c := congrArg Prod.snd h
        subst c
        exact hc (fun _ _ _ _ => rfl)
      simp [intact, hm]
    · intro c
      have hf : ((fun _ : ι => a), flipSet univ c) ∈ Set.range (diagonal ι) ↔
          ((fun _ : ι => a), c) ∈ Set.range (diagonal ι) := by
        constructor
        · rintro ⟨⟨_, b⟩, h⟩
          have he : (fun _ : ι => b) = flipSet univ c := congrArg Prod.snd h
          refine ⟨(a, !b), Prod.ext rfl (funext fun i => ?_)⟩
          simpa [diagonal, flipSet] using congrArg Bool.not (congrFun he i)
        · rintro ⟨⟨_, b⟩, h⟩
          have he : (fun _ : ι => b) = c := congrArg Prod.snd h
          subst c
          exact ⟨(a, !b), Prod.ext rfl (funext fun i => by simp [diagonal, flipSet])⟩
      simp only [intact, hf]
      split_ifs <;> rfl
  · have hz : intact ι α x = 0 := by
      funext c
      have hm : (x,c) ∉ Set.range (diagonal ι) := by
        rintro ⟨⟨a,_⟩,h⟩
        exact hx ⟨a,(congrArg Prod.fst h).symm⟩
      simp [intact, hm]
    rw [hz, coin_zero]

variable [AddCommGroup α] [One α]

theorem intact_fixed {n : ℕ} (hn : 3 ≤ n) (hcard : Fintype.card ι = n) (t : ℕ) :
    evolve jump (coin n 1) (intact ι α) t = intact ι α := by
  induction t with
  | zero => rfl
  | succ t ih =>
    funext x c
    have hs : ((fun i => x i - jump (c i)), c) ∈ Set.range (diagonal ι) ↔
        (x,c) ∈ Set.range (diagonal ι) := by
      constructor
      · rintro ⟨⟨a,b⟩,h⟩
        have hc : (fun _ : ι => b) = c := congrArg Prod.snd h
        subst c
        refine ⟨(a + jump b, b), Prod.ext (funext fun i => ?_) rfl⟩
        exact eq_sub_iff_add_eq.mp (congrFun (congrArg Prod.fst h) i)
      · rintro ⟨⟨a,b⟩,h⟩
        have hc : (fun _ : ι => b) = c := congrArg Prod.snd h
        have hx : (fun _ : ι => a) = x := congrArg Prod.fst h
        subst c
        subst x
        exact ⟨(a - jump b,b),rfl⟩
    simp only [evolve, ih, intact_coin hn hcard, intact, hs]
    split_ifs <;> rfl

/-- The conditional survivor amplitude for one discarded basis state. -/
def lostSlice (ι : Type) (u : (κ → α) × (κ → Bool))
    (x : ι → α) (c : ι → Bool) : ℂ :=
  intact (ι ⊕ κ) α (Sum.elim x u.1) (Sum.elim c u.2)

omit [Fintype κ] [DecidableEq κ] [DecidableEq α] [AddCommGroup α] [One α] in
theorem lostSlice_off (ι : Type) (u : (κ → α) × (κ → Bool))
    (hu : u ∉ Set.range (diagonal κ)) : lostSlice ι u = 0 := by
  funext x c
  have h : (Sum.elim x u.1, Sum.elim c u.2) ∉ Set.range (diagonal (ι ⊕ κ)) := by
    rintro ⟨p,hp⟩
    exact hu ⟨p,Prod.ext (funext fun i => congrFun (congrArg Prod.fst hp) (Sum.inr i))
      (funext fun i => congrFun (congrArg Prod.snd hp) (Sum.inr i))⟩
  simp [lostSlice, intact, h]

omit [AddCommGroup α] [One α] in
theorem lostSlice_on (ι κ : Type) [Fintype ι] [DecidableEq ι] [Nonempty κ]
    (a : α) (b : Bool) :
    lostSlice ι (diagonal κ (a,b)) = uniformAmp α • startAt ι a b := by
  funext x c
  have h : (Sum.elim x (fun _ : κ => a), Sum.elim c (fun _ : κ => b)) ∈
      Set.range (diagonal (ι ⊕ κ)) ↔ x = (fun _ => a) ∧ c = (fun _ => b) := by
    constructor
    · rintro ⟨p,hp⟩
      have hu : diagonal κ p = diagonal κ (a,b) := Prod.ext
        (funext fun i => congrFun (congrArg Prod.fst hp) (Sum.inr i))
        (funext fun i => congrFun (congrArg Prod.snd hp) (Sum.inr i))
      have he := diagonal_injective κ α hu
      subst p
      exact ⟨funext fun i => (congrFun (congrArg Prod.fst hp) (Sum.inl i)).symm,
        funext fun i => (congrFun (congrArg Prod.snd hp) (Sum.inl i)).symm⟩
    · rintro ⟨rfl,rfl⟩
      exact ⟨(a,b), Prod.ext (funext fun i => by cases i <;> rfl)
        (funext fun i => by cases i <;> rfl)⟩
  change intact _ _ (Sum.elim x (fun _ : κ => a)) (Sum.elim c (fun _ : κ => b)) =
    uniformAmp α * startAt ι a b x c
  simp [intact, h, startAt, mul_ite]

omit [Fintype α] in
private theorem trace_evolve_zero (n q t : ℕ) :
    evolve (jump (α := α)) (coin (ι := ι) n q) 0 t = 0 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    funext x c
    simp [evolve, ih]

omit [Fintype α] in
private theorem trace_evolve_smul (n q t : ℕ) (z : ℂ) (f : (ι → α) → (ι → Bool) → ℂ) :
    evolve jump (coin n q) (z • f) t = z • evolve jump (coin n q) f t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    funext x c
    simp only [evolve, ih, Pi.smul_apply, coin_smul]

theorem lost_measure (ι κ : Type) [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    [Nonempty κ] (n q t : ℕ) (M : ((ι → α) × (ι → Bool)) → ℝ) :
    (∑ u : (κ → α) × (κ → Bool), ∑ p, M p *
      ‖evolve jump (coin n q) (lostSlice ι u) t p.1 p.2‖ ^ 2) =
    (∑ a : α, ∑ b : Bool, ∑ p, M p *
      ‖evolve jump (coin n q) (startAt ι a b) t p.1 p.2‖ ^ 2) / (2 * (Fintype.card α : ℝ)) := by
  symm
  rw [← Fintype.sum_prod_type' (fun a b => ∑ p, M p *
    ‖evolve jump (coin n q) (startAt ι a b) t p.1 p.2‖ ^ 2), Finset.sum_div]
  refine Fintype.sum_of_injective (diagonal (α := α) κ) (diagonal_injective κ α) _ _ ?_ ?_
  · intro u hu
    simp [lostSlice_off ι u hu, trace_evolve_zero]
  · rintro ⟨a,b⟩
    rw [lostSlice_on, trace_evolve_smul, Finset.sum_div]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, uniformAmp_sq, div_eq_mul_inv]
    ring

end Thread
