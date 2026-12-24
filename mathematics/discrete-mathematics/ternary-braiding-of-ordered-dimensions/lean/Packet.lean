import RingWalk
import Trace

/-!
# Coherent packets on the infinite physical line

Use half-lattice coordinates only for the calculation of the radius.
The state, the partial trace and the measurement below are written with
physical displacements +1 and -1. All sums can include infinitely many sites.
-/

noncomputable section
open scoped Classical ComplexConjugate
open Finset Filter Topology
namespace Thread

variable {ι κ : Type}

def nearPhysical (D : ℕ) (x : ι → ℤ) : Prop := ∀ i j, |x i - x j| ≤ (D : ℤ)

def physicalEmbed (a : ℤ) (t : ℕ) (x : ι → ℤ) (i : ι) : ℤ :=
  a + 2 * x i - (t : ℤ)

theorem physicalEmbed_injective (a : ℤ) (t : ℕ) :
    Function.Injective (physicalEmbed (ι := ι) a t) := by
  intro x y h
  funext i
  have := congrFun h i
  unfold physicalEmbed at this
  omega

theorem nearPhysical_embed (a : ℤ) (t D : ℕ) (x : ι → ℤ) :
    nearPhysical D (physicalEmbed a t x) ↔ nearLine D x := by
  have he (i j : ι) : physicalEmbed a t x i - physicalEmbed a t x j = 2 * (x i - x j) := by
    unfold physicalEmbed
    ring
  simp only [nearPhysical, nearLine, he]

private theorem physicalEmbed_back (a : ℤ) (t : ℕ) (x : ι → ℤ) (c : ι → Bool) :
    (fun i => physicalEmbed a (t+1) x i - jump (c i)) = physicalEmbed a t (back x c) := by
  funext i
  cases h : c i <;> simp [physicalEmbed, jump, back, h] <;> ring

variable [Fintype ι] [DecidableEq ι]

theorem physicalEmbed_evolve (n q : ℕ) (a : ℤ) (b : Bool) (t : ℕ) (x : ι → ℤ) :
    evolve jump (coin n q) (startAt ι a b) t (physicalEmbed a t x) =
    evolve hop (coin n q) (startAt ι (0 : ℤ) b) t x := by
  induction t generalizing x with
  | zero =>
    have he : physicalEmbed a 0 x = (fun _ : ι => a) ↔ x = (fun _ : ι => (0 : ℤ)) := by
      rw [← (physicalEmbed_injective a 0).eq_iff (a := x) (b := fun _ => 0)]
      have hz : physicalEmbed a 0 (fun _ : ι => (0 : ℤ)) = (fun _ => a) := by
        funext i
        simp [physicalEmbed]
      rw [hz]
    funext c
    simp only [evolve, startAt, he]
  | succ t ih =>
    funext c
    have hc : coin n q (physicalEmbed a t (back x c)) = coin n q (back x c) := by
      apply coin_congr
      intro i j
      unfold physicalEmbed
      omega
    simp only [evolve, physicalEmbed_back, ih, hc]
    rfl

theorem physical_support (n q : ℕ) (a : ℤ) (b : Bool) (t : ℕ) {x : ι → ℤ} {c : ι → Bool}
    (h : evolve jump (coin n q) (startAt ι a b) t x c ≠ 0) :
    x ∈ Set.range (physicalEmbed a t) := by
  induction t generalizing x c with
  | zero =>
    have hx : x = (fun _ => a) := by
      by_contra hx
      simp [evolve,startAt,hx] at h
    exact ⟨0, by ext i; simp [physicalEmbed,hx]⟩
  | succ t ih =>
    let y := fun i => x i - jump (c i)
    have hn : ∃ e, evolve jump (coin n q) (startAt ι a b) t y e ≠ 0 := by
      by_contra! hn
      have hz : evolve jump (coin n q) (startAt ι a b) t y = 0 := funext hn
      change coin n q y (evolve jump (coin n q) (startAt ι a b) t y) c ≠ 0 at h
      rw [hz, coin_zero] at h
      exact h rfl
    obtain ⟨e,he⟩ := hn
    obtain ⟨z,hz⟩ := ih he
    refine ⟨move z c, ?_⟩
    have hr := physicalEmbed_back a t (move z c) c
    rw [back_move, hz] at hr
    funext i
    have hh : physicalEmbed a (t+1) (move z c) i - jump (c i) = x i - jump (c i) := congrFun hr i
    omega

theorem physical_line (ι : Type) [Fintype ι] [DecidableEq ι] (n q : ℕ)
    (a : ℤ) (b : Bool) (D t : ℕ) :
    (∑' p : (ι → ℤ) × (ι → Bool),
      if nearPhysical D p.1 then ‖evolve jump (coin n q) (startAt ι a b) t p.1 p.2‖ ^ 2 else 0) =
    ∑' p : (ι → ℤ) × (ι → Bool),
      if nearLine D p.1 then ‖evolve hop (coin n q) (startAt ι (0 : ℤ) b) t p.1 p.2‖ ^ 2 else 0 := by
  let E (p : (ι → ℤ) × (ι → Bool)) := (physicalEmbed a t p.1, p.2)
  let F (p : (ι → ℤ) × (ι → Bool)) : ℝ :=
    if nearPhysical D p.1 then ‖evolve jump (coin n q) (startAt ι a b) t p.1 p.2‖ ^ 2 else 0
  have hi : Function.Injective E := by
    intro p r h
    have hh : (E p).2 = (E r).2 := congrArg Prod.snd h
    exact Prod.ext (physicalEmbed_injective a t (congrArg Prod.fst h)) hh
  have hs : Function.support F ⊆ Set.range E := by
    intro p hp
    have hn : evolve jump (coin n q) (startAt ι a b) t p.1 p.2 ≠ 0 := by
      intro hz
      simp [F,Function.mem_support,hz] at hp
    obtain ⟨x,hx⟩ := physical_support n q a b t hn
    exact ⟨(x,p.2), Prod.ext hx rfl⟩
  change (∑' p, F p) = _
  rw [← hi.tsum_eq hs]
  apply tsum_congr
  intro p
  simp only [F, E, nearPhysical_embed, physicalEmbed_evolve]

/-- A packet has one complex amplitude per common position and direction. -/
def packet (ι : Type) [Nonempty ι] (u : ℤ × Bool → ℂ) (x : ι → ℤ) (c : ι → Bool) : ℂ :=
  if (x,c) ∈ Set.range (diagonal ι) then u (x (Classical.arbitrary ι), c (Classical.arbitrary ι))
  else 0

def packetRun (u : ℤ × Bool → ℂ) : ℕ → ℤ × Bool → ℂ
  | 0 => u
  | t+1 => fun p =>
      (1 - Complex.I)/2 * packetRun u t (p.1 - jump p.2, p.2) +
      (1 + Complex.I)/2 * packetRun u t (p.1 - jump p.2, !p.2)

variable [Nonempty ι]

@[simp] theorem packet_on (ι : Type) [Nonempty ι] (u : ℤ × Bool → ℂ) (a : ℤ) (b : Bool) :
    packet ι u (fun _ => a) (fun _ => b) = u (a,b) := by
  have hm : ((fun _ : ι => a), (fun _ : ι => b)) ∈ Set.range (diagonal ι) := ⟨(a,b),rfl⟩
  simp [packet,hm]

theorem packet_evolve {n : ℕ} (hn : 3 ≤ n) (hcard : Fintype.card ι = n)
    (u : ℤ × Bool → ℂ) (t : ℕ) :
    evolve jump (coin n 2) (packet ι u) t = packet ι (packetRun u t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    funext x c
    let y := fun i => x i - jump (c i)
    change coin n 2 y (evolve jump (coin n 2) (packet ι u) t y) c =
      packet ι (packetRun u (t + 1)) x c
    rw [ih]
    by_cases hm : (x,c) ∈ Set.range (diagonal ι)
    · obtain ⟨⟨a,b⟩,hp⟩ := hm
      have hx : (fun _ : ι => a) = x := congrArg Prod.fst hp
      have hc : (fun _ : ι => b) = c := congrArg Prod.snd hp
      subst x c
      have hf : flipSet univ (fun _ : ι => b) = fun _ => !b := by
        funext i
        simp [flipSet]
      unfold y
      rw [coin_full hn hcard, hf, packet_on, packet_on, packet_on]
      rfl
    rw [show packet ι (packetRun u (t+1)) x c = 0 by simp [packet,hm]]
    by_cases hy : ∃ a, y = fun _ => a
    · obtain ⟨a,ha⟩ := hy
      rw [ha]
      apply coin_full_aligned hn hcard
      · intro d hd
        have ho : ((fun _ : ι => a),d) ∉ Set.range (diagonal ι) := by
          rintro ⟨⟨_,b⟩,hp⟩
          have he : (fun _ : ι => b) = d := congrArg Prod.snd hp
          subst d
          exact hd (fun _ _ _ _ => rfl)
        simp [packet,ho]
      · intro hc
        let b := c (Classical.arbitrary ι)
        have hb : ∀ i, c i = b := fun i => hc i (mem_univ _) _ (mem_univ _)
        apply hm
        refine ⟨(a + jump b,b), Prod.ext (funext fun i => ?_) (funext fun i => (hb i).symm)⟩
        have ht : x i - jump (c i) = a := congrFun ha i
        rw [hb] at ht
        exact (sub_eq_iff_eq_add.mp ht).symm
    · have hz : packet ι (packetRun u t) y = 0 := by
        funext d
        have ho : (y,d) ∉ Set.range (diagonal ι) := by
          rintro ⟨⟨a,_⟩,hp⟩
          exact hy ⟨a,(congrArg Prod.fst hp).symm⟩
        simp [packet,ho]
      rw [hz, coin_zero]
      rfl

theorem packet_norm (ι : Type) [Nonempty ι] (u : ℤ × Bool → ℂ)
    (hu : Summable fun p => ‖u p‖ ^ 2) :
    Summable (fun p : (ι → ℤ) × (ι → Bool) => ‖packet ι u p.1 p.2‖ ^ 2) ∧
    (∑' p : (ι → ℤ) × (ι → Bool), ‖packet ι u p.1 p.2‖ ^ 2) = ∑' p, ‖u p‖ ^ 2 := by
  let F (p : (ι → ℤ) × (ι → Bool)) := ‖packet ι u p.1 p.2‖ ^ 2
  have h : HasSum F (∑' p, ‖u p‖ ^ 2) := by
    apply (diagonal_injective ι ℤ).hasSum_iff (f := F) _ |>.mp
    · have he : F ∘ diagonal ι = fun p => ‖u p‖ ^ 2 := by
        funext p
        exact congrArg (fun z : ℂ => ‖z‖ ^ 2) (packet_on ι u p.1 p.2)
      rw [he]
      exact hu.hasSum
    · rintro ⟨x,c⟩ hp
      change ‖packet ι u x c‖ ^ 2 = 0
      rw [packet, ite_eq_right hp]
      simp
  exact ⟨h.summable,h.tsum_eq⟩

/-- Fix one basis label of the removed walkers. -/
def packetSlice (ι : Type) [Nonempty ι] (u : ℤ × Bool → ℂ)
    (r : (κ → ℤ) × (κ → Bool)) (x : ι → ℤ) (c : ι → Bool) : ℂ :=
  packet (ι ⊕ κ) u (Sum.elim x r.1) (Sum.elim c r.2)

theorem packetSlice_off (ι : Type) [Nonempty ι] (u : ℤ × Bool → ℂ)
    (r : (κ → ℤ) × (κ → Bool)) (hr : r ∉ Set.range (diagonal κ)) :
    packetSlice ι u r = 0 := by
  funext x c
  have h : (Sum.elim x r.1, Sum.elim c r.2) ∉ Set.range (diagonal (ι ⊕ κ)) := by
    rintro ⟨p,hp⟩
    exact hr ⟨p,Prod.ext (funext fun i => congrFun (congrArg Prod.fst hp) (Sum.inr i))
      (funext fun i => congrFun (congrArg Prod.snd hp) (Sum.inr i))⟩
  simp [packetSlice, packet, h]

variable [Nonempty κ]

theorem packetSlice_on (ι κ : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι] [Nonempty κ]
    (u : ℤ × Bool → ℂ) (a : ℤ) (b : Bool) :
    packetSlice ι u (diagonal κ (a,b)) = u (a,b) • startAt ι a b := by
  funext x c
  by_cases h : x = (fun _ => a) ∧ c = (fun _ => b)
  · obtain ⟨rfl,rfl⟩ := h
    have hf : Sum.elim (fun _ : ι => a) (fun _ : κ => a) = fun _ => a := by
      funext i
      cases i <;> rfl
    have hg : Sum.elim (fun _ : ι => b) (fun _ : κ => b) = fun _ => b := by
      funext i
      cases i <;> rfl
    simp [packetSlice,diagonal,hf,hg,packet_on,startAt]
  · have ho : (Sum.elim x (fun _ : κ => a), Sum.elim c (fun _ : κ => b)) ∉
        Set.range (diagonal (ι ⊕ κ)) := by
      rintro ⟨p,hp⟩
      have hu : diagonal κ p = diagonal κ (a,b) := Prod.ext
        (funext fun i => congrFun (congrArg Prod.fst hp) (Sum.inr i))
        (funext fun i => congrFun (congrArg Prod.snd hp) (Sum.inr i))
      have he := diagonal_injective κ ℤ hu
      subst p
      exact h ⟨funext fun i => (congrFun (congrArg Prod.fst hp) (Sum.inl i)).symm,
        funext fun i => (congrFun (congrArg Prod.snd hp) (Sum.inl i)).symm⟩
    simp [packetSlice,diagonal,packet,ho,startAt,h]

theorem packet_density (ι κ : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι] [Nonempty κ]
    (u : ℤ × Bool → ℂ) (p r : (ι → ℤ) × (ι → Bool)) :
    (∑' l : (κ → ℤ) × (κ → Bool),
      packetSlice ι u l p.1 p.2 * conj (packetSlice ι u l r.1 r.2)) =
    ∑' z : ℤ × Bool, (↑(‖u z‖ ^ 2) : ℂ) * startAt ι z.1 z.2 p.1 p.2 *
        conj (startAt ι z.1 z.2 r.1 r.2) := by
  let F (l : (κ → ℤ) × (κ → Bool)) :=
    packetSlice ι u l p.1 p.2 * conj (packetSlice ι u l r.1 r.2)
  have hs : Function.support F ⊆ Set.range (diagonal κ) := by
    intro l hl
    by_contra hh
    simp [F, Function.mem_support,packetSlice_off ι u l hh] at hl
  change (∑' l, F l) = _
  rw [← (diagonal_injective κ ℤ).tsum_eq hs]
  apply tsum_congr
  rintro ⟨a,b⟩
  simp only [F,packetSlice_on,Pi.smul_apply,smul_eq_mul,map_mul,← Complex.normSq_eq_norm_sq,
    ← Complex.mul_conj]
  ring

def lineDiameter (ι : Type) [Fintype ι] [DecidableEq ι]
    (n D : ℕ) (b : Bool) (t : ℕ) : ℝ :=
  ∑' p : (ι → ℤ) × (ι → Bool),
    if nearLine D p.1 then ‖evolve hop (coin n 2) (startAt ι (0 : ℤ) b) t p.1 p.2‖ ^ 2 else 0

def packetProbability (ι κ : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (n D : ℕ) (u : ℤ × Bool → ℂ) (t : ℕ) : ℝ :=
  ∑' l : (κ → ℤ) × (κ → Bool), ∑' p : (ι → ℤ) × (ι → Bool),
    if nearPhysical D p.1 then
      ‖evolve jump (coin n 2) (packetSlice ι u l) t p.1 p.2‖ ^ 2 else 0

omit [Nonempty ι] in
private theorem packet_evolve_smul (n t : ℕ) (z : ℂ) (f : (ι → ℤ) → (ι → Bool) → ℂ) :
    evolve jump (coin n 2) (z • f) t = z • evolve jump (coin n 2) f t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    funext x c
    simp only [evolve, ih, Pi.smul_apply, coin_smul]

theorem packet_measure (ι κ : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι] [Nonempty κ]
    (n D : ℕ) (u : ℤ × Bool → ℂ) (t : ℕ) :
    packetProbability ι κ n D u t =
    ∑' z : ℤ × Bool, ‖u z‖ ^ 2 * lineDiameter ι n D z.2 t := by
  let F (l : (κ → ℤ) × (κ → Bool)) := ∑' p : (ι → ℤ) × (ι → Bool),
    if nearPhysical D p.1 then
      ‖evolve jump (coin n 2) (packetSlice ι u l) t p.1 p.2‖ ^ 2 else 0
  have hz : evolve (jump (α := ℤ)) (coin (ι := ι) n 2) 0 t = 0 := by
    simpa using packet_evolve_smul (ι := ι) n t 0 0
  have hs : Function.support F ⊆ Set.range (diagonal κ) := by
    intro l hl
    by_contra hh
    simp [F, Function.mem_support,packetSlice_off ι u l hh, hz] at hl
  change (∑' l, F l) = _
  rw [← (diagonal_injective κ ℤ).tsum_eq hs]
  apply tsum_congr
  rintro ⟨a,b⟩
  unfold F lineDiameter
  rw [← physical_line ι n 2 a b D t, ← tsum_mul_left]
  apply tsum_congr
  intro p
  simp only [packetSlice_on, packet_evolve_smul, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow,
    mul_ite, mul_zero]

theorem packet_measure_split (ι κ : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι] [Nonempty κ]
    (n D : ℕ) (u : ℤ × Bool → ℂ) (hu : Summable fun p => ‖u p‖ ^ 2) (t : ℕ) :
    packetProbability ι κ n D u t =
    (∑' a : ℤ, ‖u (a,false)‖ ^ 2) * lineDiameter ι n D false t +
    (∑' a : ℤ, ‖u (a,true)‖ ^ 2) * lineDiameter ι n D true t := by
  rw [packet_measure]
  let F (z : ℤ × Bool) := ‖u z‖ ^ 2 * lineDiameter ι n D z.2 t
  have hf (b : Bool) : Summable (fun a : ℤ => F (a,b)) := by
    have he : Function.Injective (fun a : ℤ => (a,b)) :=
      fun _ _ h => (Prod.mk.inj h).1
    exact (hu.comp_injective he).mul_right (lineDiameter ι n D b t)
  have hn : 0 ≤ F := by
    intro z
    unfold F lineDiameter
    apply mul_nonneg (sq_nonneg _)
    exact tsum_nonneg (fun _ => by split <;> positivity)
  have hh : Summable F := by
    apply (summable_prod_of_nonneg hn).mpr
    refine ⟨fun _ => (hasSum_fintype _).summable, ?_⟩
    simp only [tsum_bool]
    exact (hf false).add (hf true)
  change (∑' z, F z) = _
  rw [hh.tsum_prod]
  simp only [tsum_bool, (hf false).tsum_add (hf true)]
  simp only [F, tsum_mul_right]

theorem packet_loss (ι κ : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι] [Nonempty κ]
    (n D : ℕ) (u : ℤ × Bool → ℂ) (hu : Summable fun p => ‖u p‖ ^ 2)
    (h : ∀ b : Bool, Tendsto (fun t => ∑' p : (ι → ℤ) × (ι → Bool),
      if nearLine D p.1 then ‖evolve hop (coin n 2) (startAt ι (0 : ℤ) b) t p.1 p.2‖ ^ 2
      else 0) atTop (𝓝 0)) :
    Tendsto (packetProbability ι κ n D u) atTop (𝓝 0) := by
  change ∀ b : Bool, Tendsto (lineDiameter ι n D b) atTop (𝓝 0) at h
  have he := ((h false).const_mul (∑' a : ℤ, ‖u (a,false)‖ ^ 2)).add
    ((h true).const_mul (∑' a : ℤ, ‖u (a,true)‖ ^ 2))
  have hp : packetProbability ι κ n D u = fun t =>
      (∑' a : ℤ, ‖u (a,false)‖ ^ 2) * lineDiameter ι n D false t +
      (∑' a : ℤ, ‖u (a,true)‖ ^ 2) * lineDiameter ι n D true t :=
    funext (packet_measure_split ι κ n D u hu)
  rw [hp]
  simpa only [mul_zero, add_zero] using he

end Thread
