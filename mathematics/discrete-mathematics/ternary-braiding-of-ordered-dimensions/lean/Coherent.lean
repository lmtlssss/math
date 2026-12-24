import Energy
open Finset Filter Topology ComplexConjugate
noncomputable section
namespace Thread
variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]

structure Window where
  S : Finset ℤ
  h : ℤ → ℂ
  unit : ∑ a ∈ S, ‖h a‖ ^ 2 ≤ 1

def Window.apply (v : Window) (f : Amp ι) : Amp ι :=
  fun x c => ∑ a ∈ v.S, v.h a * f (tr x a) c

omit [Fintype ι] [DecidableEq ι] in
theorem Window.bound (v : Window) {f : Amp ι} (hf : FS f) (x : ι → ℤ) (c : ι → Bool) :
    ‖v.apply f x c‖ ^ 2 ≤ mass f x c := by
  have hs := (hf.slice_sum x c).sum_le_tsum v.S (fun _ _ => sq_nonneg _)
  calc
    _ ≤ (∑ a ∈ v.S, ‖v.h a‖ * ‖f (tr x a) c‖)^2 := by
      apply pow_le_pow_left₀ (norm_nonneg _)
      simpa only [Window.apply,norm_mul] using norm_sum_le v.S (fun a => v.h a * f (tr x a) c)
    _ ≤ (∑ a ∈ v.S, ‖v.h a‖^2) * ∑ a ∈ v.S, ‖f (tr x a) c‖^2 :=
      Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    _ ≤ 1 * ∑ a ∈ v.S, ‖f (tr x a) c‖^2 :=
      mul_le_mul_of_nonneg_right v.unit (by positivity)
    _ ≤ _ := by rw [one_mul]; exact hs

omit [Fintype ι] [DecidableEq ι] in
theorem Window.vanish (v : ℕ → Window) {f : ℕ → Amp ι} (hf : ∀ t, FS (f t))
    {x : ι → ℤ} {c : ι → Bool} {k : ℕ → ℕ} (hk : Tendsto k atTop atTop)
    (hm : Tendsto (fun t => mass (f t) x c) atTop (𝓝 0)) :
    Tendsto (fun t => (v t).apply (f (k t)) x c) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have hh := (hm.comp hk).sqrt
  rw [Real.sqrt_zero] at hh
  apply squeeze_zero (fun _ => norm_nonneg _) _ hh
  intro t
  exact Real.le_sqrt_of_sq_le ((v t).bound (hf _) x c)

variable (A : Law ι)

omit [Nonempty ι] in
theorem Law.sums (x : ι → ℤ) (S : Finset ℤ) (f : ℤ → (ι → Bool) → ℂ) :
    A.C x (∑ a ∈ S, f a) = ∑ a ∈ S, A.C x (f a) := by
  induction S using Finset.induction_on with
  | empty => simp [A.zero]
  | insert i s hi ih => rw [sum_insert hi,sum_insert hi,A.add,ih]

omit [Nonempty ι] in
theorem Window.out (v : Window) (f : Amp ι) :
    A.out (v.apply f) = v.apply (A.out f) := by
  funext x c
  have h : v.apply f x = ∑ a ∈ v.S, v.h a • f (tr x a) := by
    ext1 d
    simp [Window.apply,Finset.sum_apply]
  simp only [Law.out,h,A.sums,A.smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  simp [Window.apply,Law.out,A.trans]

theorem Window.first (v : Window) (b : Bool) :
    FS (v.apply (A.run b 0)) ∧ energy (v.apply (A.run b 0)) ≤ 1 := by
  let p (a : ℤ) : Basis ι := (fun _ => -a,fun _ => b)
  have inj : Function.Injective p := by
    intro a d he
    have := congrFun (congrArg Prod.fst he) (Classical.arbitrary ι)
    simpa [p] using this
  have eq (x : ι → ℤ) (c : ι → Bool) (a : ℤ) :
      A.run b 0 (tr x a) c = if p a = (x,c) then 1 else 0 := by
    have ht : tr x a = 0 ↔ (fun _ : ι => -a) = x := by
      constructor
      · intro e
        ext i
        have := congrFun e i
        simp only [tr,Pi.zero_apply] at this
        omega
      · rintro rfl
        ext i
        simp [tr]
    rw [A.first]; simp [ht,p,eq_comm]
  have hz (r : Basis ι) (hr : r ∉ v.S.image p) : v.apply (A.run b 0) r.1 r.2 = 0 := by
    apply sum_eq_zero
    intro a ha
    rw [eq,ite_eq_right (fun h => hr (mem_image.mpr ⟨a,ha,h⟩)),mul_zero]
  constructor
  · apply (v.S.image p).finite_toSet.subset
    intro r hr
    exact by_contra fun hn => hr (hz r hn)
  · unfold energy
    rw [tsum_eq_sum (s := v.S.image p) (fun r hr => by simp [hz r hr]),sum_image inj.injOn]
    have hv (a : ℤ) (ha : a ∈ v.S) : v.apply (A.run b 0) (p a).1 (p a).2 = v.h a := by
      simp [Window.apply,eq,inj.eq_iff,ha]
    exact (sum_congr rfl (fun a ha => by rw [hv a ha])).le.trans v.unit

omit [Nonempty ι] in
theorem Window.step (v : Window) (b : Bool) (t : ℕ) (x : ι → ℤ) (c : ι → Bool) :
    v.apply (A.run b (t+1)) (move x c) c = A.out (v.apply (A.run b t)) x c := by
  rw [Window.out]
  simp only [Window.apply,tr_move,A.advance]

theorem Window.total (v : Window) (b : Bool) (t : ℕ) :
    FS (v.apply (A.run b t)) ∧ energy (v.apply (A.run b t)) ≤ 1 := by
  have h := A.conserve (f := fun r => v.apply (A.run b r)) (v.first A b).1 (v.step A b) t
  exact ⟨h.1,h.2.le.trans (v.first A b).2⟩

def Law.focus (b : Bool) (x : ι → ℤ) (c : ι → Bool) (t : ℕ) : Window where
  S := ((A.unit b t).1.slice x c).toFinset
  h a := conj (A.run b t (tr x a) c)
  unit := by
    simp only [RCLike.norm_conj]
    exact ((A.unit b t).1.cut _ (tr_inj x c) _).trans (A.unit b t).2.le

theorem Law.readout (b : Bool) (x : ι → ℤ) (c : ι → Bool) (t : ℕ) :
    (A.focus b x c t).apply (A.run b t) x c = (mass (A.run b t) x c : ℂ) := by
  let S := ((A.unit b t).1.slice x c).toFinset
  have he (a : ℤ) (ha : a ∉ S) : ‖A.run b t (tr x a) c‖^2 = 0 := by
    simp only [S,Set.Finite.mem_toFinset,Function.mem_support,not_not] at ha
    simp [ha]
  rw [mass,tsum_eq_sum he,Complex.ofReal_sum]
  apply sum_congr rfl
  intro a _
  simp [Law.focus,Complex.conj_mul']

end Thread
