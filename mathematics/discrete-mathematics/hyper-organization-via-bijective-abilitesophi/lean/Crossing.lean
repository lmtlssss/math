import Profile
import Mathlib.Tactic.FinCases

/-! Relabeling preserves every coordinate budget. A four-wire example also
shows that two profiles in the same permutation orbit can cross. -/
noncomputable section
namespace Abilitesophi.Crossing
open Projection Finset Real

section Relabel
variable {I J : Type} [DecidableEq I] [Fintype I] [DecidableEq J] [Fintype J]

def rename (e : I ≃ J) : Bits I ≃ Bits J :=
  ⟨fun x j => x (e.symm j), fun y i => y (e i),
    by intro x; funext i; simp, by intro y; funext j; simp⟩

theorem same_reading (P : Law (Bits I)) (e : I ≃ J) (S : Finset I) :
    deficit P S = deficit (push P (rename e)) (S.map e.toEmbedding) := by
  let T := S.map e.toEmbedding
  let a : S ≃ T := S.equivMap e.toEmbedding
  let E : Bits T ≃ Bits S := rename a.symm
  have he : push (push (push P (rename e)) (view T)) E = push P (view S) := by
    rw [push_comp,push_comp]
    have h : (E ∘ view T) ∘ rename e = view S := by
      funext x i
      change x (e.symm (e i.val)) = x i.val
      rw [e.symm_apply_apply]
    rw [h]
  unfold deficit
  rw [card_map,← he,bijective]

theorem profile_le (P : Law (Bits I)) (e : I ≃ J) (k : ℕ) :
    D P k ≤ D (push P (rename e)) k := by
  obtain ⟨S,hs,h⟩ := maximizing P k
  rw [h,same_reading P e S]
  exact at_most _ (by rw [card_map]; exact hs)

theorem relabel (P : Law (Bits I)) (e : I ≃ J) (k : ℕ) :
    D (push P (rename e)) k = D P k := by
  apply le_antisymm _ (profile_le P e k)
  have h := profile_le (push P (rename e)) e.symm k
  have eq : rename e.symm ∘ rename e = id := by
    funext x i
    change x (e.symm (e i)) = x i
    rw [e.symm_apply_apply]
  rwa [push_comp,eq,push_id] at h
end Relabel

abbrev Four := Fin 4
abbrev Cube := Bits Four
def left (x : Four) : Bool := decide (x.val ≥ 2)
def right (x : Four) : Bool := decide (x.val % 2 = 1)
def first (x : Four) : Cube := ![false,left x,right x,left x ^^ right x]
def second (x : Four) : Cube := ![left x,left x,left x,right x]

def rearrange : Cube ≃ Cube where
  toFun x := ![x 1,x 0 ^^ x 1,x 3 ^^ x 2,x 2]
  invFun y := ![y 1 ^^ y 0,y 0,y 3,y 2 ^^ y 3]
  left_inv x := by funext i; fin_cases i <;> simp
  right_inv y := by funext i; fin_cases i <;> simp

theorem rearrange_first : rearrange ∘ first = second := by
  funext x i
  fin_cases i <;> simp [rearrange,first,second]

def count (f : Four → Cube) (S : Finset Four) (x : Four) :=
  (univ.filter (fun y : Four => ∀ j ∈ S, f y j = f x j)).card

def height (f : Four → Cube) (S : Finset Four) :=
  if count f S 0 = 4 then 2 else if count f S 0 = 2 then 1 else 0

def bestX (k : ℕ) := if k = 0 then 0 else if k = 4 then 2 else 1
def bestY (k : ℕ) := if k ≤ 1 then 0 else if k = 2 then 1 else 2

def Correct (f : Four → Cube) (d : ℕ → ℕ) :=
  (∀ S : Finset Four, (∀ x : Four, count f S x = 2^height f S) ∧
    S.card + height f S ≤ 2 + d S.card) ∧
  ∀ k : Fin 5, ∃ S : Finset Four, S.card = k.val ∧ S.card + height f S = 2 + d k.val

theorem correct_X : Correct first bestX := by
  unfold Correct
  decide +kernel

theorem correct_Y : Correct second bestY := by
  unfold Correct
  decide +kernel

def draws : Law Four where
  p _ := 1/4
  pos _ := by norm_num
  total := by rw [sum_const,card_univ,nsmul_eq_mul]; norm_num [Four]

theorem two_fair_bits : H draws = 2 := by
  have h₂ := log_pos (show (1:ℝ) < 2 by norm_num)
  have h : log 4 = 2 * log 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num,log_pow]
    norm_num
  change (∑ _a : Four, Concentration.atom (1/4)) / log 2 = 2
  rw [sum_const,card_univ,nsmul_eq_mul,div_eq_iff h₂.ne']
  simp [Four,Concentration.atom,one_div,log_inv,h]

theorem fibre_count (f : Four → Cube) (S : Finset Four) (x : Four) :
    (cell (view S ∘ f) (view S (f x))).card = count f S x := by
  unfold count
  congr 1
  ext y
  simp only [cell,mem_filter,mem_univ,true_and,Function.comp_apply]
  constructor
  · intro h i hi
    exact congrFun h ⟨i,hi⟩
  · intro h
    funext i
    exact h i.val i.property

theorem reading (f : Four → Cube) (d : ℕ → ℕ) (c : Correct f d) (S : Finset Four) :
    deficit (push draws f) S = S.card + (height f S:ℝ) - 2 := by
  have hp : 0 < (2:ℝ)^height f S := by positivity
  have eq (x : Four) :
      (push draws (view S ∘ f)).p ((view S ∘ f) x) = (2:ℝ)^height f S * draws.p x := by
    change Circulation.aggregate (view S ∘ f) draws.p (view S (f x)) = _
    rw [agg_sum]
    change (∑ _y ∈ cell (view S ∘ f) (view S (f x)), (1/4:ℝ)) = _ * (1/4:ℝ)
    rw [sum_const,nsmul_eq_mul,fibre_count,(c.1 S).1]
    push_cast
    rfl
  have h := Profile.equal_loss draws (view S ∘ f) hp eq
  rw [two_fair_bits,log_pow,mul_div_cancel_right₀ _ (log_pos (by norm_num : (1:ℝ)<2)).ne'] at h
  rw [deficit,push_comp]
  linarith

theorem optimal (f : Four → Cube) (d : ℕ → ℕ) (c : Correct f d) (k : Fin 5) :
    D (push draws f) k.val = d k.val := by
  apply le_antisymm
  · have hk : k.val ≤ Fintype.card Four := by rw [Fintype.card_fin]; omega
    obtain ⟨S,hs,h⟩ := exact_size (push draws f) hk
    rw [h,reading f d c S,sub_le_iff_le_add,add_comm (d k.val:ℝ)]
    rw [← hs]
    exact_mod_cast (c.1 S).2
  · obtain ⟨S,hs,h⟩ := c.2 k
    apply le_trans _ (at_most (push draws f) hs.le)
    rw [reading f d c S,le_sub_iff_add_le,add_comm (d k.val:ℝ)]
    exact_mod_cast h.ge

theorem crossing :
    let P := push draws first
    let Q := push P rearrange
    (∀ k : Fin 5, D P k.val = bestX k.val ∧ D Q k.val = bestY k.val) ∧
    D Q 1 < D P 1 ∧ D P 3 < D Q 3 ∧ mean P = mean Q := by
  intro P Q
  have he : Q = push draws second := by
    rw [show Q = push (push draws first) rearrange by rfl,push_comp,rearrange_first]
  rw [he]
  have a := optimal first bestX correct_X
  have b := optimal second bestY correct_Y
  refine ⟨fun k => ⟨a k,b k⟩,?_,?_,?_⟩
  · exact (b 1).trans_lt ((show (bestY 1:ℝ) < bestX 1 by norm_num [bestY,bestX]).trans_eq
      (a 1).symm)
  · exact (a 3).trans_lt ((show (bestX 3:ℝ) < bestY 3 by norm_num [bestY,bestX]).trans_eq
      (b 3).symm)
  · have ha (k : ℕ) (hk : k < 5) : D P k = bestX k := a ⟨k,hk⟩
    have hb (k : ℕ) (hk : k < 5) : D (push draws second) k = bestY k := b ⟨k,hk⟩
    unfold mean area Δ
    rw [Fintype.card_fin]
    norm_num [sum_range_succ,ha,hb,bestX,bestY]

end Abilitesophi.Crossing
