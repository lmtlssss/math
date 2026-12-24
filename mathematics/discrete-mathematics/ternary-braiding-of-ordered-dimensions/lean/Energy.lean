import Walk
noncomputable section
open Finset Filter Topology
namespace Thread
variable {ι : Type} [Fintype ι] [DecidableEq ι]

abbrev Amp (ι : Type) := (ι → ℤ) → (ι → Bool) → ℂ
abbrev Basis (ι : Type) := (ι → ℤ) × (ι → Bool)
def FS (f : Amp ι) : Prop := (Function.support (Function.uncurry f)).Finite

def energy (f : Amp ι) : ℝ :=
  ∑' p : Basis ι, ‖f p.1 p.2‖ ^ 2

structure Law (ι : Type) [Fintype ι] [DecidableEq ι] where
  C : (ι → ℤ) → ((ι → Bool) → ℂ) → (ι → Bool) → ℂ
  zero : ∀ x, C x 0 = 0
  norm : ∀ x f, ∑ c, ‖C x f c‖ ^ 2 = ∑ c, ‖f c‖ ^ 2
  add : ∀ x f g, C x (f + g) = C x f + C x g
  smul : ∀ x (r : ℂ) f, C x (r • f) = r • C x f
  cont : ∀ x, Continuous (C x)
  trans : ∀ x a, C (tr x a) = C x
  single : ∀ (x : ι → ℤ) (i : ι), (∀ j, x j = x i → j = i) → ∀ (b : Bool) f,
    ∑ c, (if c i = b then ‖C x f c‖ ^ 2 else 0) =
    ∑ c, (if c i = b then ‖f c‖ ^ 2 else 0)
  rigid : ∀ x (s : Finset ι) (a : ℤ) f, (∀ i, i ∈ s ↔ x i = a) → 2 ≤ s.card →
    (∀ c, ¬Aligned s c → f c = 0) → (∀ c, ¬Aligned s c → C x f c = 0) →
    (∀ c, f (flipSet s c) = -f c) ∧ (∀ c, C x f (flipSet s c) = -C x f c)

def forward : Equiv.Perm (Basis ι) where
  toFun p := (move p.1 p.2,p.2)
  invFun p := (back p.1 p.2,p.2)
  left_inv p := by simp
  right_inv p := by simp

omit [Fintype ι] [DecidableEq ι] in
theorem FS.summ {f : Amp ι} (h : FS f) :
    Summable (fun p : Basis ι => ‖f p.1 p.2‖ ^ 2) := by
  apply summable_of_hasFiniteSupport
  exact Set.Finite.subset h (by intro p; simp [Function.mem_support,Function.uncurry])

theorem FS.sum {f : Amp ι} (h : FS f) :
    energy f = ∑' x : ι → ℤ, ∑ c : ι → Bool, ‖f x c‖^2 := by
  rw [energy,h.summ.tsum_prod]
  simp only [tsum_fintype]

omit [Fintype ι] [DecidableEq ι] in
theorem FS.coord {f : Amp ι} (h : FS f) (x : ι → ℤ) (c : ι → Bool) :
    ‖f x c‖ ^ 2 ≤ energy f :=
  h.summ.le_tsum (x,c) (fun _ _ => sq_nonneg _)

omit [Fintype ι] [DecidableEq ι] in
theorem FS.cut {f : Amp ι} (h : FS f) {α : Type} (p : α → Basis ι)
    (hp : Function.Injective p) (s : Finset α) :
    ∑ i ∈ s, ‖f (p i).1 (p i).2‖ ^ 2 ≤ energy f := by
  classical
  rw [← Finset.sum_image (f := fun a : Basis ι => ‖f a.1 a.2‖ ^ 2) hp.injOn]
  exact h.summ.sum_le_tsum _ (fun _ _ => sq_nonneg _)

omit [Fintype ι] [DecidableEq ι] in
theorem tr_inj [Nonempty ι] (x : ι → ℤ) (c : ι → Bool) :
    Function.Injective fun a => (tr x a, c) := by
  intro a b he
  have := congrFun (congrArg Prod.fst he) (Classical.arbitrary ι)
  simpa [tr] using this

omit [Fintype ι] [DecidableEq ι] in
theorem FS.slice [Nonempty ι] {f : Amp ι} (h : FS f) (x : ι → ℤ) (c : ι → Bool) :
    (Function.support (fun a => f (tr x a) c)).Finite :=
  Set.Finite.preimage (tr_inj x c).injOn h

omit [Fintype ι] [DecidableEq ι] in
theorem FS.slice_sum [Nonempty ι] {f : Amp ι} (h : FS f) (x : ι → ℤ) (c : ι → Bool) :
    Summable (fun a => ‖f (tr x a) c‖^2) :=
  by
    apply summable_of_hasFiniteSupport
    exact (h.slice x c).subset (by intro a; simp [Function.mem_support])

variable (A : Law ι)

def Law.out (f : Amp ι) : Amp ι := fun x => A.C x (f x)

theorem Law.fs_out {f : Amp ι} (h : FS f) : FS (A.out f) := by
  have ht := (Set.Finite.image Prod.fst h).prod (Set.finite_univ (α := ι → Bool))
  apply ht.subset
  rintro ⟨x,c⟩ hx
  refine ⟨?_,Set.mem_univ _⟩
  by_contra hn
  have hz : f x = 0 := by
    funext d
    exact of_not_not fun e => hn ⟨(x,d),e,rfl⟩
  simp [Function.mem_support,Law.out,hz,A.zero] at hx

theorem Law.energy_out {f : Amp ι} (h : FS f) : energy (A.out f) = energy f := by
  rw [(A.fs_out h).sum,h.sum]
  simp only [Law.out,A.norm]

theorem Law.nz (x : ι → ℤ) (f : (ι → Bool) → ℂ) : f = 0 ↔ A.C x f = 0 := by
  constructor
  · rintro rfl; exact A.zero x
  · intro he
    have h := A.norm x f
    rw [he] at h
    simp only [Pi.zero_apply,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0), sum_const_zero] at h
    funext c
    simpa using (Finset.sum_eq_zero_iff_of_nonneg (fun d _ => sq_nonneg ‖f d‖)).mp
      h.symm c (mem_univ _)

omit [Fintype ι] [DecidableEq ι] in
theorem transport {f g : Amp ι} (h : FS g) (he : ∀ x c, f (move x c) c = g x c) :
    FS f ∧ energy f = energy g := by
  constructor
  · apply (Set.Finite.image forward h).subset
    rintro ⟨x,c⟩ hx
    refine ⟨(back x c,c),?_,?_⟩
    · change g (back x c) c ≠ 0
      rw [← he,move_back]
      exact hx
    · simp [forward]
  · unfold energy
    rw [← Equiv.tsum_eq (forward (ι := ι)) (fun p : Basis ι => ‖f p.1 p.2‖^2)]
    simp only [forward, Equiv.coe_fn_mk, he]

theorem Law.conserve {f : ℕ → Amp ι} (hi : FS (f 0))
    (hs : ∀ t x c, f (t+1) (move x c) c = A.out (f t) x c) (t : ℕ) :
    FS (f t) ∧ energy (f t) = energy (f 0) := by
  induction t with
  | zero => exact ⟨hi,rfl⟩
  | succ t ih =>
    obtain ⟨hg,he⟩ := transport (A.fs_out ih.1) (hs t)
    exact ⟨hg,he.trans ((A.energy_out ih.1).trans ih.2)⟩

def Law.run (b : Bool) := evolve hop A.C (startAt ι (0 : ℤ) b)

theorem Law.first (b : Bool) (x : ι → ℤ) (c : ι → Bool) :
    A.run b 0 x c = if x = 0 ∧ c = (fun _ => b) then 1 else 0 := rfl

theorem Law.advance (b : Bool) (t : ℕ) x c :
    A.run b (t+1) (move x c) c = A.out (A.run b t) x c := by
  change A.C (back (move x c) c) (A.run b t (back (move x c) c)) c = _
  rw [back_move]; rfl

theorem Law.start (b : Bool) : FS (A.run b 0) ∧ energy (A.run b 0) = 1 := by
  let p : Basis ι := (0,fun _ => b)
  have he (a : Basis ι) : A.run b 0 a.1 a.2 = if a = p then 1 else 0 := by
    rw [A.first]; simp [p,Prod.ext_iff]
  constructor
  · apply (Set.finite_singleton p).subset
    intro a
    simp [Function.mem_support,Function.uncurry,he]
  · unfold energy
    simp [he, apply_ite]

theorem Law.unit (b : Bool) (t : ℕ) : FS (A.run b t) ∧ energy (A.run b t) = 1 := by
  obtain ⟨hh,he⟩ := A.conserve (A.start b).1 (A.advance b) t
  exact ⟨hh,he.trans (A.start b).2⟩

def Law.flow (b : Bool) : Flow ι where
  f := A.run b
  g t := A.out (A.run b t)
  ff t := (A.unit b t).1
  fg t := A.fs_out (A.unit b t).1
  step := A.advance b
  init x c := by rw [A.first]; split <;> simp_all
  bound t := (A.unit b t).2.le
  singleton t x i h b' := A.single x i h b' _

end Thread
