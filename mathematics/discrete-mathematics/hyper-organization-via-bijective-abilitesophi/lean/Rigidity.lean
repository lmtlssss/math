import Imperfect
import Profile

/-! Exact rigidity at the last proper marginal. The law is determined by its
last Walsh coefficient. The entropy bound is sharp at precisely its endpoints. -/
noncomputable section
namespace Abilitesophi.Rigidity
open Projection Finset Real
open Imperfect (chi coeff wall uniform delta tv spread)
open Concentration (atom binary)
open scoped Classical
variable {I : Type} [DecidableEq I] [Fintype I]

def Flat (P : Law (Bits I)) :=
  ∀ S : Finset I, S.card + 1 = Fintype.card I → push P (view S) = uniform S

theorem coeff_bound (P : Law (Bits I)) : |coeff P.p| ≤ 1 := by
  unfold coeff
  apply (abs_sum_le_sum_abs _ _).trans
  conv_rhs => rw [← P.total]
  apply le_of_eq
  apply sum_congr rfl
  intro x _
  rw [abs_mul,abs_of_nonneg (P.pos x)]
  rcases Imperfect.chi_values x with e|e <;> simp [e]

theorem model_mass (M : Finset I) (p : ℝ) :
    Imperfect.model M (1-2*p) = Profile.mass M p := by
  funext x
  rw [Imperfect.model,Profile.mass,Profile.word_count]
  rfl

theorem uniform_read {M S : Finset I} (h : M.Nonempty) {p : ℝ}
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hs : ¬ M ⊆ S) :
    push (Profile.law h hp hp') (view S) = uniform S := by
  apply law_ext
  intro b
  rw [Profile.missing h hp hp' hs]
  change 1 / _ = (Fintype.card (Bits S):ℝ)⁻¹
  rw [Profile.word_count,Fintype.card_coe,one_div]

variable [Nonempty I]

theorem flat_law {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) :
    Flat (Profile.law (univ_nonempty (α := I)) hp hp') := by
  intro S hs
  apply uniform_read
  intro sub
  have := card_le_card sub
  rw [card_univ] at this
  omega

theorem flat_uniform : Flat (uniform I) := by
  have h : uniform I = Profile.law (univ_nonempty (α := I))
      (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num) := by
    apply law_ext
    intro x
    change (Fintype.card (Bits I):ℝ)⁻¹ = Profile.mass univ (1/2) x
    rw [Profile.word_count,Profile.mass]
    ring
  rw [h]
  apply flat_law

theorem flat_spread (P : Law (Bits I)) (h : Flat P) : P = spread P := by
  have hz (i : I) : delta P i = 0 := by
    have hc : (univ.erase i).card + 1 = Fintype.card I := by
      rw [card_erase_add_one (mem_univ i),card_univ]
    unfold delta wall
    rw [h _ hc,flat_uniform _ hc]
    simp [tv]
  have e := Imperfect.imperfect P
  simp only [hz,sum_const_zero,tv] at e
  apply law_ext
  intro x
  have he : |P.p x - (spread P).p x| ≤ ∑ y, |P.p y - (spread P).p y| :=
    single_le_sum (f := fun y => |P.p y - (spread P).p y|) (fun _ _ => abs_nonneg _) (mem_univ x)
  exact sub_eq_zero.mp (abs_nonpos_iff.mp (by linarith))

theorem as_law (P : Law (Bits I)) (h : Flat P) :
    ∃ (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1),
      P = Profile.law (univ_nonempty (α := I)) hp hp' := by
  obtain ⟨lo,hi⟩ := abs_le.mp (coeff_bound P)
  refine ⟨(1 - coeff P.p)/2,by linarith,by linarith,?_⟩
  apply (flat_spread P h).trans
  apply law_ext
  intro x
  change (1 + chi x * coeff P.p) / (Fintype.card (Bits I) : ℝ) =
    Profile.mass univ ((1-coeff P.p)/2) x
  rw [Profile.mass,Profile.word_count]
  change (1 + chi x * coeff P.p) / _ = (1 + (1 - 2*((1-coeff P.p)/2))*chi x) / _
  ring

theorem exact_rigidity (P : Law (Bits I)) :
    Flat P ↔ ∃ α : ℝ, -1 ≤ α ∧ α ≤ 1 ∧ ∀ x,
      P.p x = (1 + α * Wiring.marks univ x) / 2^Fintype.card I := by
  constructor
  · intro h
    obtain ⟨p,hp,hp',rfl⟩ := as_law P h
    exact ⟨1-2*p,by linarith,by linarith,fun _ => rfl⟩
  · rintro ⟨α,lo,hi,h⟩
    have e : P = Profile.law (univ_nonempty (α := I))
        (show 0 ≤ (1-α)/2 by linarith) (by linarith) := by
      apply law_ext
      intro x
      rw [h]
      change _ = Profile.mass univ ((1-α)/2) x
      rw [Profile.mass,show 1-2*((1-α)/2)=α by ring]
    rw [e]
    apply flat_law

theorem deficit_cap (P : Law (Bits I)) (h : Flat P) :
    Δ P ≤ 1 ∧ (Δ P = 1 ↔
      P = Profile.law (univ_nonempty (α := I)) (le_refl (0:ℝ)) zero_le_one ∨
      P = Profile.law (univ_nonempty (α := I)) zero_le_one (le_refl (1:ℝ))) := by
  obtain ⟨p,hp,hp',rfl⟩ := as_law P h
  have h₂ := log_pos (show (1:ℝ) < 2 by norm_num)
  have b : 0 ≤ binary p := by
    have u := mul_nonpos_of_nonneg_of_nonpos hp (log_nonpos hp hp')
    have v := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hp')
      (log_nonpos (sub_nonneg.mpr hp') (by linarith))
    unfold binary
    linarith
  constructor
  · rw [Profile.entropy_deficit]
    exact sub_le_self _ (div_nonneg b h₂.le)
  constructor
  · intro e
    rcases hp.eq_or_lt with rfl|l
    · exact Or.inl rfl
    rcases hp'.eq_or_lt with rfl|u
    · exact Or.inr rfl
    have k : 0 < binary p := by
      have a := mul_neg_of_pos_of_neg l (log_neg l u)
      have v := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hp')
        (log_nonpos (sub_nonneg.mpr hp') (by linarith))
      unfold binary
      linarith
    rw [Profile.entropy_deficit] at e
    linarith [div_pos k h₂]
  · intro he
    rcases he with e|e <;> rw [e,Profile.entropy_deficit] <;> simp [binary]

theorem exact_profile (P : Law (Bits I)) (h : Flat P) (k : ℕ) :
    D P k = if k < Fintype.card I then 0 else Δ P := by
  obtain ⟨p,hp,hp',rfl⟩ := as_law P h
  rw [Profile.step,card_univ]

end Abilitesophi.Rigidity

namespace Abilitesophi.Rigidity
open Projection Finset Real
open Imperfect (uniform)
open Concentration (atom)
open scoped Classical
variable {I : Type} [DecidableEq I] [Fintype I]

theorem strict_tangent {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) (hne : x ≠ y) :
    atom x < y - x - x * log y := by
  unfold atom
  rcases hx.eq_or_lt with h|h
  · simpa [← h] using hy
  have a := mul_lt_mul_of_pos_left
    (log_lt_sub_one_of_pos (div_pos hy h)
      (show y / x ≠ 1 from fun e => hne ((div_eq_one_iff_eq h.ne').mp e).symm)) h
  rw [log_div hy.ne' h.ne',mul_sub x (y/x),mul_div_cancel₀ _ h.ne'] at a
  linarith

theorem maximal_entropy (P : Law (Bits I)) (h : (Fintype.card I:ℝ) ≤ H P) :
    P = uniform I := by
  let y := (Fintype.card (Bits I):ℝ)⁻¹
  have hy : 0 < y := inv_pos.mpr (by exact_mod_cast Fintype.card_pos)
  have h₂ := log_pos (show (1:ℝ) < 2 by norm_num)
  apply law_ext
  intro x
  change P.p x = y
  by_contra ne
  have strict : (∑ z, atom (P.p z)) < ∑ z, (y - P.p z - P.p z * log y) := by
    apply sum_lt_sum
    · exact fun z _ => tangent (P.pos z) hy
    · exact ⟨x,mem_univ _,strict_tangent (P.pos x) hy ne⟩
  have sumy : ∑ _z : Bits I, y = 1 := (uniform I).total
  rw [sum_sub_distrib,sum_sub_distrib,sumy,P.total,← sum_mul,P.total] at strict
  have logy : log y = -((Fintype.card I:ℝ)* log 2) := by
    unfold y
    rw [log_inv,Profile.word_count,log_pow]
  rw [logy] at strict
  rw [H,le_div_iff₀ h₂] at h
  linarith

theorem zero_marginal (P : Law (Bits I)) {S : Finset I} (h : deficit P S ≤ 0) :
    push P (view S) = uniform S := by
  apply maximal_entropy
  rw [Fintype.card_coe]
  exact sub_nonpos.mp h

variable [Nonempty I]

theorem mean_iff (P : Law (Bits I)) (hp : 0 < Δ P) :
    mean P = (Fintype.card I:ℝ) ↔ Flat P := by
  constructor
  · intro h S hs
    rw [mean,div_eq_iff hp.ne',area,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul] at h
    have hs' : S.card < Fintype.card I := by omega
    have w : D P S.card ≤ ∑ j ∈ range (Fintype.card I), D P j :=
      single_le_sum (f := D P) (fun j _ =>
        (no_wires P).symm.le.trans (increasing P (Nat.zero_le j))) (mem_range.mpr hs')
    apply zero_marginal
    exact (at_most P (S := S) le_rfl).trans (by linarith)
  · intro h
    obtain ⟨p,hp₀,hp₁,rfl⟩ := as_law P h
    rw [Profile.mean_rank _ _ _ hp,card_univ]

end Abilitesophi.Rigidity

namespace Abilitesophi.Rigidity
open Projection Finset Real
open Concentration (atom)
open scoped Classical

/-! Equality at a smaller support. Any departure from uniform conditional
weights in a single fibre would lower the entropy strictly. -/
section Fibres
variable {A B : Type} [Fintype A] [Fintype B]

theorem strict_cell (P : Law A) (s : Finset A) {M : ℝ} (hM : 0 < M)
    (hc : (s.card:ℝ) = M) (a : A) (ha : a ∈ s)
    (ne : P.p a ≠ (∑ z ∈ s, P.p z) / M) :
    let w := ∑ z ∈ s, P.p z
    ∑ z ∈ s, atom (P.p z) < atom w + w * log M := by
  intro w
  have hw : 0 ≤ w := sum_nonneg (fun z _ => P.pos z)
  have hw' : 0 < w := by
    rcases hw.eq_or_lt with h|h
    · have z : P.p a = 0 := le_antisymm
        ((single_le_sum (fun z _ => P.pos z) ha).trans h.ge) (P.pos a)
      exact False.elim (ne (z.trans (by change 0 = w / M; rw [← h,zero_div])))
    exact h
  have hp := div_pos hw' hM
  calc
    _ < ∑ z ∈ s, (w/M - P.p z - P.p z * log (w/M)) := by
      apply sum_lt_sum (fun z _ => tangent (P.pos z) hp)
      exact ⟨a,ha,strict_tangent (P.pos a) hp ne⟩
    _ = s.card * (w/M) - w - w * log (w/M) := by
      rw [sum_sub_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,← sum_mul]
    _ = _ := by
      rw [hc,mul_div_cancel₀ _ hM.ne',log_div hw'.ne' hM.ne']
      unfold atom
      ring

theorem conditional (P : Law A) (f : A → B) {M : ℝ}
    (hM : 0 < M) (hc : ∀ b, ((cell f b).card:ℝ) = M)
    (h : H P = H (push P f) + log M / log 2) (x : A) :
    P.p x = (push P f).p (f x) / M := by
  by_contra ne
  have eq (b : B) : (push P f).p b = ∑ a ∈ cell f b, P.p a := agg_sum _ _ _
  have he : (∑ a, atom (P.p a)) < (∑ b, atom ((push P f).p b)) + log M := by
    have total : ∑ b, ∑ a ∈ cell f b, atom (P.p a) = ∑ a, atom (P.p a) :=
      sum_fiberwise univ f (fun a => atom (P.p a))
    rw [← total]
    calc
      _ < ∑ b, (atom ((push P f).p b) + (push P f).p b * log M) := by
        simp only [eq]
        apply sum_lt_sum (fun b _ => (cell_bounds P (cell f b) hM (hc b).le).2)
        rw [eq] at ne
        exact ⟨f x,mem_univ _,strict_cell P _ hM (hc (f x)) x (by simp [cell]) ne⟩
      _ = _ := by rw [sum_add_distrib,← sum_mul,(push P f).total,one_mul]
  unfold H at h
  rw [← add_div] at h
  exact (div_lt_div_of_pos_right he (log_pos (by norm_num : (1:ℝ)<2))).ne h

end Fibres

variable {I : Type} [DecidableEq I] [Fintype I]

theorem flat_minor (P : Law (Bits I)) (S : Finset I)
    (h : ∀ k < S.card, D P k = 0) : Flat (push P (view S)) := by
  intro T ht
  rw [Fintype.card_coe] at ht
  let a : S ↪ I := Function.Embedding.subtype _
  let U := T.map a
  let e : T ≃ U := T.equivMap a
  let E : Bits U ≃ Bits T :=
    ⟨fun y i => y (e i),fun z j => z (e.symm j),by intro y; funext j; simp,
      by intro z; funext i; simp⟩
  have eq : push (push P (view S)) (view T) = push (push P (view U)) E := by
    rw [push_comp,push_comp]
    rfl
  have hc : U.card = T.card := card_map a
  have ha : deficit P U ≤ 0 := (at_most P le_rfl).trans_eq (h U.card (by omega))
  rw [eq]
  apply maximal_entropy
  rw [bijective,Fintype.card_coe,← hc]
  exact sub_nonpos.mp ha

theorem jump (P : Law (Bits I)) (m : ℕ) (hm : 1 ≤ m) (hm' : m ≤ Fintype.card I)
    (hz : ∀ k < m, D P k = 0) (hd : D P m = Δ P) :
    ∃ (S : Finset I) (hs : S.Nonempty) (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1),
      S.card = m ∧ P = Profile.law hs hp hp' := by
  obtain ⟨S,hc,he⟩ := exact_size P hm'
  have hs : S.Nonempty := card_pos.mp (by omega)
  let _ : Nonempty S := hs.to_subtype
  have flat := flat_minor P S (fun k hk => hz k (by omega))
  obtain ⟨p,hp,hp',hu⟩ := as_law _ flat
  refine ⟨S,hs,p,hp,hp',hc,?_⟩
  let r := (2:ℝ)^(Fintype.card I-S.card)
  have hr : 0 < r := by unfold r; positivity
  have fibres (b : Bits S) : ((cell (view S) b).card:ℝ) = r := by
    rw [extensions]
    unfold r
    push_cast
    rfl
  have ent : H P = H (push P (view S)) + log r / log 2 := by
    rw [he,deficit,Δ,endpoint] at hd
    unfold r
    rw [log_pow,mul_div_cancel_right₀ _ (log_pos (by norm_num : (1:ℝ)<2)).ne',
      Nat.cast_sub (card_le_univ S)]
    linarith
  apply law_ext
  intro x
  have e : Wiring.marks univ (view S x) = Wiring.marks S x := by
    change (∏ i : S, Wiring.sign (x i.val)) = ∏ i ∈ S, Wiring.sign (x i)
    rw [← attach_eq_univ]
    exact prod_attach S (fun i => Wiring.sign (x i))
  rw [conditional P _ hr fibres ent x,hu]
  change Profile.mass univ p (view S x) / r = Profile.mass S p x
  rw [Profile.mass,Profile.mass,e,Fintype.card_coe]
  unfold r
  have pow : (2:ℝ)^S.card * 2^(Fintype.card I-S.card) = 2^Fintype.card I := by
    rw [← pow_add,Nat.add_sub_of_le (card_le_univ _)]
  rw [← pow]
  ring


theorem nonuniform_iff [Nonempty I] (P : Law (Bits I)) (hne : P ≠ Imperfect.uniform I) :
    mean P = (Fintype.card I:ℝ) ↔ Flat P := by
  apply mean_iff
  by_contra! h
  rw [Δ,endpoint] at h
  exact hne (maximal_entropy P (sub_nonpos.mp h))

theorem noisy_deficit {M : Finset I} (h : M.Nonempty) {p ε : ℝ}
    (hp : 0 ≤ p) (hp' : p ≤ 1) (he : 0 ≤ ε) (he' : ε ≤ 1) :
    let α := (1-2*p)*(1-2*ε)^M.card
    let q := (1-α)/2
    ∃ Q : Law (Bits I), Q.p = Imperfect.noisy ε (Profile.law h hp hp').p ∧
      Δ Q = 1 - Concentration.binary q / log 2 := by
  intro α q
  have hb : |α| ≤ 1 := by
    unfold α
    rw [abs_mul,abs_pow]
    apply (mul_le_of_le_one_right (abs_nonneg _) _).trans
    · exact abs_le.mpr ⟨by linarith,by linarith⟩
    · exact pow_le_one₀ (abs_nonneg _) (abs_le.mpr ⟨by linarith,by linarith⟩)
  obtain ⟨lo,hi⟩ := abs_le.mp hb
  have hq : 0 ≤ q := by unfold q; linarith
  have hq' : q ≤ 1 := by unfold q; linarith
  refine ⟨Profile.law h hq hq',?_,Profile.entropy_deficit _ _ _⟩
  change Profile.mass M q = Imperfect.noisy ε (Profile.mass M p)
  rw [← model_mass,← model_mass,Imperfect.noisy_marks]
  rw [show 1-2*q = α by unfold q; ring]

end Abilitesophi.Rigidity
