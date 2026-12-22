import Projection
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Total variation on the binary cube, exact wall marginals, and the surviving
Walsh coefficient after removing all coordinates one at a time. -/
noncomputable section
namespace Abilitesophi.Imperfect
open Projection Finset
open scoped Classical
variable {I : Type} [Fintype I] [DecidableEq I]

def sign (b : Bool) : ℝ := if b then -1 else 1
def chi (x : Bits I) := ∏ i, sign (x i)
def flip (i : I) (x : Bits I) : Bits I := fun j => if j = i then !(x j) else x j

omit [Fintype I] in
theorem flip_flip (i : I) (x : Bits I) : flip i (flip i x) = x := by
  funext j
  by_cases h : j = i <;> simp [flip,h]

omit [Fintype I] in
theorem flip_comm (i j : I) (x : Bits I) : flip i (flip j x) = flip j (flip i x) := by
  funext k
  unfold flip
  split_ifs <;> rfl

def swap (i : I) : Bits I ≃ Bits I :=
  ⟨flip i,flip i,flip_flip i,flip_flip i⟩

theorem sum_flip (f : Bits I → ℝ) (i : I) : ∑ x, f (flip i x) = ∑ x, f x :=
  Equiv.sum_comp (swap i) f

theorem chi_flip (i : I) (x : Bits I) : chi (flip i x) = -chi x := by
  have h (b : Bool) : sign (!b) = -sign b := by cases b <;> norm_num [sign]
  unfold chi
  rw [← mul_prod_erase _ _ (mem_univ i),← mul_prod_erase _ (fun j => sign (x j)) (mem_univ i)]
  have he : ∏ j ∈ univ.erase i, sign (flip i x j) = ∏ j ∈ univ.erase i, sign (x j) := by
    apply prod_congr rfl
    intro j hj
    simp [flip,(mem_erase.mp hj).1]
  rw [he,show flip i x i = !(x i) by simp [flip],h,neg_mul]

omit [DecidableEq I] in
theorem chi_values (x : Bits I) : chi x = 1 ∨ chi x = -1 := by
  have e : chi x ^ 2 = 1 := by
    rw [chi,← prod_pow]
    apply prod_eq_one
    intro i _
    cases h : x i <;> norm_num [sign]
  exact sq_eq_one_iff.mp e

theorem chi_sum [Nonempty I] : ∑ x : Bits I, chi x = 0 := by
  obtain ⟨i⟩ := ‹Nonempty I›
  have e := sum_flip chi i
  simp_rw [chi_flip,sum_neg_distrib] at e
  linarith

def tv {A : Type} [Fintype A] (f g : A → ℝ) := (∑ x, |f x - g x|) / 2
def avg (i : I) (f : Bits I → ℝ) (x : Bits I) := (f x + f (flip i x)) / 2
def alt (i : I) (f : Bits I → ℝ) (x : Bits I) := (f x - f (flip i x)) / 2
def coeff (f : Bits I → ℝ) := ∑ x, chi x * f x

theorem coeff_alt (f : Bits I → ℝ) (i : I) : coeff (alt i f) = coeff f := by
  have h := sum_flip (fun x => chi x * f (flip i x)) i
  simp_rw [chi_flip,flip_flip,neg_mul,sum_neg_distrib] at h
  unfold coeff alt
  simp_rw [← mul_div_assoc,mul_sub]
  simp only [div_eq_mul_inv,← sum_mul]
  rw [sum_sub_distrib,← h]
  ring

theorem contract (i : I) (f : Bits I → ℝ) : tv (alt i f) 0 ≤ tv f 0 := by
  unfold tv alt
  simp only [Pi.zero_apply,sub_zero,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  calc
    _ ≤ ∑ x, (|f x| + |f (flip i x)|)/2 := by
      apply sum_le_sum
      intro x _
      exact div_le_div_of_nonneg_right (abs_sub _ _) (by norm_num)
    _ = _ := by
      simp only [div_eq_mul_inv,← sum_mul]
      rw [sum_add_distrib,sum_flip (fun x => |f x|) i]
      ring

theorem contract_avg (i j : I) (f : Bits I → ℝ) :
    tv (avg i (alt j f)) 0 ≤ tv (avg i f) 0 := by
  have h : avg i (alt j f) = alt j (avg i f) := by
    funext x
    unfold avg alt
    rw [flip_comm j i]
    ring
  rw [h]
  exact contract j _

theorem step_distance (f g : Bits I → ℝ) (i : I) :
    tv f (alt i g) ≤ tv f g + tv (avg i g) 0 := by
  unfold tv
  rw [← add_div,← sum_add_distrib]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply sum_le_sum
  intro x _
  rw [Pi.zero_apply,sub_zero,show f x - alt i g x = (f x - g x) + avg i g x by
    unfold alt avg; ring]
  exact abs_add_le _ _

theorem eliminate (f : Bits I → ℝ) (s : Finset I) :
    ∃ g : Bits I → ℝ, (∀ i ∈ s, ∀ x, g (flip i x) = -g x) ∧ coeff g = coeff f ∧
      (∀ i, tv (avg i g) 0 ≤ tv (avg i f) 0) ∧
      tv f g ≤ ∑ i ∈ s, tv (avg i f) 0 := by
  induction s using Finset.induction_on with
  | empty => exact ⟨f,by simp,rfl,fun _ => le_rfl,by simp [tv]⟩
  | @insert i s hi ih =>
    obtain ⟨g,ho,hc,ha,hd⟩ := ih
    refine ⟨alt i g,?_,(coeff_alt _ _).trans hc,fun j => (contract_avg j i g).trans (ha j),?_⟩
    · intro j hj x
      rcases mem_insert.mp hj with rfl|h
      · unfold alt
        rw [flip_flip]
        ring
      · unfold alt
        rw [flip_comm i j,ho j h,ho j h]
        ring
    · rw [sum_insert hi,add_comm]
      exact (step_distance f g i).trans (add_le_add hd (ha i))

theorem constant_of_flips (f : Bits I → ℝ) (h : ∀ i x, f (flip i x) = f x)
    (x y : Bits I) : f x = f y := by
  have aux (s : Finset I) : ∀ z : Bits I, (∀ j ∉ s, z j = y j) → f z = f y := by
    induction s using Finset.induction_on with
    | empty =>
      intro z hz
      exact congrArg f (funext fun j => hz j (notMem_empty _))
    | @insert i s _ ih =>
      intro z hz
      by_cases b : z i = y i
      · apply ih
        intro j hj
        by_cases e : j = i
        · simpa [e] using b
        · exact hz j (by simp [hj,e])
      · rw [← h i z]
        apply ih
        intro j hj
        by_cases e : j = i
        · subst j
          simp only [flip,ite_true]
          revert b
          cases z i <;> cases y i <;> simp
        · exact (show flip i z j = z j by simp [flip,e]).trans (hz j (by simp [hj,e]))
  exact aux univ x (by simp)

theorem final_odd (g : Bits I → ℝ) (ho : ∀ i x, g (flip i x) = -g x)
    (x : Bits I) : g x = chi x * coeff g / Fintype.card (Bits I) := by
  have c (y : Bits I) : chi y * g y = chi x * g x := by
    apply constant_of_flips (fun z => chi z * g z) _ y x
    intro i z
    rw [chi_flip,ho,neg_mul_neg]
  have e : coeff g = (Fintype.card (Bits I):ℝ) * (chi x * g x) := by
    unfold coeff
    have h : (∑ y, chi y * g y) = ∑ _y : Bits I, chi x * g x := sum_congr rfl (fun y _ => c y)
    rw [h,sum_const,card_univ,nsmul_eq_mul]
  rw [e]
  have hc : 0 < (Fintype.card (Bits I):ℝ) := by exact_mod_cast Fintype.card_pos
  rcases chi_values x with a|a <;> rw [a] <;> field_simp

def uniform (I : Type) [Fintype I] [DecidableEq I] : Law (Bits I) where
  p _ := (Fintype.card (Bits I) : ℝ)⁻¹
  pos _ := by positivity
  total := by
    rw [sum_const,card_univ,nsmul_eq_mul,mul_inv_cancel₀]
    exact Nat.cast_ne_zero.mpr Fintype.card_pos.ne'

def wall (i : I) := view ((univ : Finset I).erase i)

theorem wall_size (i : I) (b : Bits ((univ : Finset I).erase i)) :
    (cell (wall i) b).card = 2 := by
  rw [wall,extensions,card_erase_of_mem (mem_univ i),card_univ]
  have h : 0 < Fintype.card I := Fintype.card_pos_iff.mpr ⟨i⟩
  rw [show Fintype.card I - (Fintype.card I - 1) = 1 by omega,pow_one]

theorem pair_wall (i : I) (x : Bits I) :
    cell (wall i) (wall i x) = {x,flip i x} := by
  have h : x ≠ flip i x := by
    intro e
    have b := congrFun e i
    simp [flip] at b
  apply Eq.symm
  apply eq_of_subset_of_card_le
  · have e : wall i (flip i x) = wall i x := by
      funext j
      simp [wall,view,flip,(mem_erase.mp j.property).1]
    intro y hy
    simp only [mem_insert,mem_singleton] at hy
    rcases hy with rfl|rfl
    · simp [cell]
    · simp [cell,e]
  · rw [wall_size]
    simp [h]

theorem wall_point (P : Law (Bits I)) (i : I) (x : Bits I) :
    (push P (wall i)).p (wall i x) = P.p x + P.p (flip i x) := by
  have h : x ≠ flip i x := by
    intro e
    have b := congrFun e i
    simp [flip] at b
  change Circulation.aggregate _ _ _ = _
  rw [agg_sum,pair_wall,sum_pair h]

def delta (P : Law (Bits I)) (i : I) :=
  tv (push P (wall i)).p (push (uniform I) (wall i)).p

theorem wall_distance (P : Law (Bits I)) (i : I) :
    tv (avg i (P.p - (uniform I).p)) 0 = delta P i := by
  let a := fun b => |(push P (wall i)).p b - (push (uniform I) (wall i)).p b|
  have e (x : Bits I) : |avg i (P.p - (uniform I).p) x - (0 : Bits I → ℝ) x| =
      a (wall i x)/2 := by
    unfold a avg
    rw [wall_point,wall_point,Pi.zero_apply,sub_zero,Pi.sub_apply,Pi.sub_apply,abs_div,
      abs_of_pos (by norm_num : (0:ℝ) < 2)]
    congr 2
    ring
  unfold delta tv
  simp_rw [e]
  congr 1
  rw [← sum_fiberwise univ (wall i) (fun x => a (wall i x) / 2)]
  apply sum_congr rfl
  intro b _
  have he : (univ.filter (fun y => wall i y = b)) = cell (wall i) b := by
    ext y
    simp [cell]
  rw [he]
  calc
    _ = ∑ _x ∈ cell (wall i) b, a b/2 := by
      apply sum_congr rfl
      intro x hx
      have h : wall i x = b := by simpa [cell] using hx
      rw [h]
    _ = a b := by rw [sum_const,wall_size,nsmul_eq_mul]; norm_num; ring

theorem class_formula (f : Bits I → ℝ) (x : Bits I) :
    (∑ y, f y) + chi x * coeff f = 2 * ∑ y ∈ cell (chi (I:=I)) (chi x), f y := by
  unfold coeff
  rw [mul_sum,← sum_add_distrib,cell,sum_filter,mul_sum]
  apply sum_congr rfl
  intro y _
  rcases chi_values x with a|a <;> rcases chi_values y with b|b <;> norm_num [a,b] <;> ring

variable [Nonempty I]

theorem class_count (x : Bits I) :
    (Fintype.card (Bits I):ℝ) = 2 * (cell (chi (I:=I)) (chi x)).card := by
  simpa [coeff,chi_sum] using class_formula (fun _ => 1) x

def spread (P : Law (Bits I)) : Law (Bits I) where
  p x := (1 + chi x * coeff P.p) / Fintype.card (Bits I)
  pos x := by
    have h := class_formula P.p x
    rw [P.total] at h
    rw [h]
    exact div_nonneg (mul_nonneg (by norm_num) (sum_nonneg fun y _ => P.pos y)) (by positivity)
  total := by
    have h : 0 < (Fintype.card (Bits I):ℝ) := by exact_mod_cast Fintype.card_pos
    simp only [div_eq_mul_inv,← sum_mul,sum_add_distrib,sum_const,card_univ,
      nsmul_eq_mul,mul_one,chi_sum,zero_mul,add_zero,mul_inv_cancel₀ h.ne']

theorem spread_average (P : Law (Bits I)) (x : Bits I) :
    (spread P).p x = (∑ y ∈ cell (chi (I:=I)) (chi x), P.p y) / (cell (chi (I:=I)) (chi x)).card := by
  have h := class_formula P.p x
  rw [P.total] at h
  unfold spread
  dsimp
  rw [h,class_count x,mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0)]

theorem imperfect (P : Law (Bits I)) : tv P.p (spread P).p ≤ ∑ i, delta P i := by
  let f := P.p - (uniform I).p
  obtain ⟨g,ho,hc,_,hd⟩ := eliminate f univ
  have he : coeff f = coeff P.p := by
    unfold f coeff uniform
    simp only [Pi.sub_apply,mul_sub,sum_sub_distrib,← sum_mul,chi_sum,zero_mul,sub_zero]
  have hh (x : Bits I) : f x - g x = P.p x - (spread P).p x := by
    rw [final_odd g (fun i => ho i (mem_univ i)),hc,he]
    simp only [f,Pi.sub_apply,uniform,spread,div_eq_mul_inv]
    ring
  have et : tv f g = tv P.p (spread P).p := by simp only [tv,hh]
  unfold f at hd
  simp_rw [wall_distance] at hd
  exact et ▸ hd

end Abilitesophi.Imperfect

namespace Abilitesophi.Imperfect
open Projection Finset
variable {I : Type} [Fintype I] [DecidableEq I]

def marks (M : Finset I) (x : Bits I) := ∏ i ∈ M, sign (x i)
def bern (ε : ℝ) (b : Bool) : ℝ := if b then ε else 1-ε
def err (ε : ℝ) (e : Bits I) := ∏ i, bern ε (e i)

theorem err_total (ε : ℝ) : (∑ e : Bits I, err ε e) = 1 := by
  have h : (∑ b : Bool, bern ε b) = 1 := by simp [bern]
  unfold err
  rw [← Fintype.prod_sum (fun _ : I => bern ε)]
  simp only [h,prod_const_one]

def errors (ε : ℝ) (h : 0 ≤ ε) (h' : ε ≤ 1) : Law (Bits I) where
  p := err ε
  pos e := prod_nonneg fun i _ => by unfold bern; split <;> linarith
  total := err_total ε

theorem mean_sign (ε : ℝ) : (∑ b : Bool, bern ε b * sign b) = 1-2*ε := by
  simp [bern,sign]
  ring

theorem mean_marks (M : Finset I) (ε : ℝ) :
    (∑ e : Bits I, err ε e * marks M e) = (1-2*ε)^M.card := by
  let a (i : I) (b : Bool) := bern ε b * (if i ∈ M then sign b else 1)
  have h (e : Bits I) : err ε e * marks M e = ∏ i, a i (e i) := by
    simp only [a,prod_mul_distrib,marks,err]
    simp
  have f (i : I) : (∑ b, a i b) = if i ∈ M then 1-2*ε else 1 := by
    by_cases hi : i ∈ M
    · simp only [a,hi,ite_true,mean_sign]
    · simp [a,hi,bern]
  simp_rw [h]
  rw [← Fintype.prod_sum a]
  simp_rw [f]
  simp

def noisy (ε : ℝ) (p : Bits I → ℝ) (y : Bits I) :=
  ∑ e : Bits I, err ε e * p (fun i => y i ^^ e i)

def model (M : Finset I) (α : ℝ) (x : Bits I) :=
  (1 + α * marks M x) / (Fintype.card (Bits I) : ℝ)

omit [Fintype I] [DecidableEq I] in
theorem marks_xor (M : Finset I) (x e : Bits I) :
    marks M (fun i => x i ^^ e i) = marks M x * marks M e := by
  unfold marks
  rw [← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  have h (b c : Bool) : sign (b ^^ c) = sign b * sign c := by
    cases b <;> cases c <;> norm_num [sign]
  exact h _ _

theorem noisy_marks (M : Finset I) (ε α : ℝ) :
    noisy ε (model M α) = model M (α * (1-2*ε)^M.card) := by
  funext y
  have h (e : Bits I) :
      err ε e * model M α (fun i => y i ^^ e i) =
      (err ε e + (α * marks M y)*(err ε e * marks M e)) * (Fintype.card (Bits I):ℝ)⁻¹ := by
    unfold model
    rw [marks_xor,div_eq_mul_inv]
    ring
  unfold noisy
  simp_rw [h]
  rw [← sum_mul,sum_add_distrib,← mul_sum,err_total,mean_marks,model,div_eq_mul_inv]
  ring

theorem noisy_answer (i : I) (ε α : ℝ) :
    noisy ε (model {i} α) = model {i} (α * (1-2*ε)) := by
  simpa using noisy_marks {i} ε α

end Abilitesophi.Imperfect
