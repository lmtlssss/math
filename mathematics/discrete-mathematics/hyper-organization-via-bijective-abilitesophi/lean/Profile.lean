import Projection
import Wiring

/-! The exact parity profile for an arbitrary nonempty marked support.
The proof pairs addresses along a marked coordinate. It also gives the sharp
case of the finite-fibre entropy bound when weights agree on every fibre. -/
noncomputable section
namespace Abilitesophi.Profile
open Projection Wiring Finset Real
open Concentration (atom atom_mul binary)
open scoped Classical

section Equal
variable {A B : Type} [Fintype A] [Fintype B]

theorem equal_loss (P : Law A) (f : A → B) {r : ℝ} (hr : 0 < r)
    (eq : ∀ x, (push P f).p (f x) = r * P.p x) :
    H P = H (push P f) + log r / log 2 := by
  have e (x : A) :
      atom (P.p x) = P.p x * (-log ((push P f).p (f x))) + P.p x * log r := by
    rcases (P.pos x).eq_or_lt with h|h
    · simp [← h,atom]
    · rw [eq,log_mul hr.ne' h.ne']
      unfold atom
      ring
  have s : ∑ x, P.p x * (-log ((push P f).p (f x))) = ∑ b, atom ((push P f).p b) := by
    rw [← sum_fiberwise univ f]
    apply sum_congr rfl
    intro b _
    calc
      _ = ∑ x ∈ cell f b, P.p x * (-log ((push P f).p b)) := by
        apply sum_congr rfl
        intro x hx
        rw [(mem_filter.mp hx).2]
      _ = _ := by
        rw [← sum_mul,← agg_sum,mul_neg]
        rfl
  unfold H
  rw [← add_div]
  simp_rw [e,sum_add_distrib,s,← sum_mul,P.total,one_mul]
end Equal

section Parity
variable {I : Type} [DecidableEq I]

def swap (i : I) : Bits I ≃ Bits I := Function.Involutive.toPerm
  (fun x j => if i = j then !(x j) else x j)
  (by intro x; funext j; by_cases h : i = j <;> simp [h])

theorem swap_at (i : I) (x : Bits I) (j : I) :
    swap i x j = if i = j then !(x j) else x j := rfl

theorem marked_swap {M : Finset I} {i : I} (hi : i ∈ M) (x : Bits I) :
    marks M (swap i x) = -marks M x := by
  have e : marks (M.erase i) (swap i x) = marks (M.erase i) x := by
    apply prod_congr rfl
    intro j hj
    simp [swap_at,Ne.symm (mem_erase.mp hj).1]
  unfold marks at *
  rw [← mul_prod_erase _ _ hi,← mul_prod_erase _ (fun j => Wiring.sign (x j)) hi,e]
  cases u : x i <;> simp [swap_at,u,Wiring.sign]

theorem hidden_swap {S : Finset I} {i : I} (hi : i ∉ S) (x : Bits I) :
    view S (swap i x) = view S x := by
  funext j
  have h : i ≠ j.val := by rintro rfl; exact hi j.property
  simp [view,swap_at,h]

variable [Fintype I]
def scale (I : Type) [Fintype I] := (2:ℝ) / 2^Fintype.card I

theorem scale_pos (I : Type) [Fintype I] : 0 < scale I := by unfold scale; positivity

def mass (M : Finset I) (p : ℝ) (x : Bits I) :=
  (1+(1-2*p)*marks M x) / 2^Fintype.card I

theorem pair {M : Finset I} {i : I} (hi : i ∈ M) (p : ℝ) (x : Bits I) :
    mass M p x + mass M p (swap i x) = scale I := by
  rw [mass,mass,marked_swap hi,scale]
  ring

theorem paired_sum (f : Bits I → ℝ) (i : I) :
    ∑ x, (f x + f (swap i x)) = 2 * ∑ x, f x := by
  rw [sum_add_distrib,Equiv.sum_comp,two_mul]

theorem word_count (I : Type) [Fintype I] [DecidableEq I] :
    (Fintype.card (Bits I):ℝ) = 2^Fintype.card I := by
  simp [Bits]

theorem mass_total {M : Finset I} (h : M.Nonempty) (p : ℝ) :
    ∑ x, mass M p x = 1 := by
  obtain ⟨i,hi⟩ := h
  have e := paired_sum (mass M p) i
  simp only [pair hi,sum_const,card_univ,nsmul_eq_mul,word_count,scale] at e
  rw [mul_div_cancel₀ _ (by positivity)] at e
  linarith

def law {M : Finset I} (h : M.Nonempty) {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) :
    Law (Bits I) where
  p := mass M p
  pos x := by
    unfold mass
    apply div_nonneg _ (by positivity)
    rcases signs M x with e|e <;> rw [e] <;> linarith
  total := mass_total h p

variable {M S : Finset I} (h : M.Nonempty) {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)

theorem missing (hs : ¬ M ⊆ S) (b : Bits S) :
    (push (law h hp hp') (view S)).p b = 1 / 2^S.card := by
  obtain ⟨i,hi,his⟩ := not_subset.mp hs
  let f := fun x => if view S x = b then mass M p x else 0
  have add x : f x + f (swap i x) = if view S x = b then scale I else 0 := by
    unfold f
    rw [hidden_swap his]
    split <;> simp [pair hi]
  have e := paired_sum f i
  simp only [add] at e
  have count : ∑ x, (if view S x = b then scale I else 0) =
      (2:ℝ)^(Fintype.card I-S.card) * scale I := by
    have he : (univ.filter fun x => view S x = b) = cell (view S) b := by
      ext x; simp [cell]
    rw [← sum_filter,he,sum_const,nsmul_eq_mul,extensions]
    push_cast
    rfl
  rw [count,scale] at e
  have sf : ∑ x, f x = (push (law h hp hp') (view S)).p b := by
    change _ = Circulation.aggregate _ _ _
    unfold Circulation.aggregate
    apply sum_congr rfl
    intro x _
    by_cases hy : view S x = b <;> simp [f,law,hy]
  rw [← sf]
  have c : (2:ℝ)^Fintype.card I = 2^(Fintype.card I-S.card) * 2^S.card := by
    rw [← pow_add,Nat.sub_add_cancel (card_le_univ S)]
  rw [c] at e
  have d : (2:ℝ)^(Fintype.card I-S.card) *
      (2 / (2^(Fintype.card I-S.card) * 2^S.card)) = 2 * (1/2^S.card) := by
    field_simp
  linarith

theorem hidden (hs : ¬ M ⊆ S) : deficit (law h hp hp') S = 0 := by
  unfold deficit H
  simp only [missing h hp hp' hs,sum_const,card_univ,nsmul_eq_mul,word_count,
    Fintype.card_coe,atom,log_div one_ne_zero (by positivity : (2:ℝ)^S.card ≠ 0),
    log_one,log_pow]
  have hl := (log_pos (by norm_num : (1:ℝ)<2)).ne'
  field_simp
  ring

theorem inside (hs : M ⊆ S) (x : Bits I) :
    (push (law h hp hp') (view S)).p (view S x) =
      (2:ℝ)^(Fintype.card I-S.card) * (law h hp hp').p x := by
  change Circulation.aggregate (view S) (mass M p) _ = _ * mass M p x
  rw [agg_sum]
  have e (y : Bits I) (hy : y ∈ cell (view S) (view S x)) : mass M p y = mass M p x := by
    have hv : view S y = view S x := by simpa [cell] using hy
    have m : marks M y = marks M x := by
      apply prod_congr rfl
      intro i hi
      exact congrArg Wiring.sign (congrFun hv ⟨i,hs hi⟩)
    rw [mass,mass,m]
  rw [sum_congr rfl e,sum_const,nsmul_eq_mul,extensions]
  push_cast
  rfl

theorem visible (hs : M ⊆ S) : deficit (law h hp hp') S = Δ (law h hp hp') := by
  have e := equal_loss (law h hp hp') (view S) (by positivity) (inside h hp hp' hs)
  rw [log_pow,mul_div_cancel_right₀ _ (log_pos (by norm_num : (1:ℝ)<2)).ne',
    Nat.cast_sub (card_le_univ S)] at e
  rw [deficit,Δ,endpoint]
  linarith

theorem step (k : ℕ) : D (law h hp hp') k = if k < M.card then 0 else Δ (law h hp hp') := by
  split
  next lt =>
    obtain ⟨S,hs,e⟩ := maximizing (law h hp hp') k
    rw [e,hidden h hp hp' (fun sub => (not_le.mpr lt) ((card_le_card sub).trans hs))]
  next ge =>
    apply le_antisymm (at_top _ _)
    exact (visible h hp hp' (Subset.refl M)).symm.le.trans (at_most _ (le_of_not_gt ge))

theorem every_rank {q : ℝ} (hq : 0 < q) (below : q ≤ Δ (law h hp hp')) :
    radius (law h hp hp') below = M.card := by
  apply le_antisymm
  · rw [radius_le,step,ite_eq_right (lt_irrefl _)]
    exact below
  · by_contra! lt
    have e := Nat.find_spec (reached (law h hp hp') below)
    change q ≤ D _ (radius (law h hp hp') below) at e
    rw [step,ite_eq_left lt] at e
    exact (not_le.mpr hq) e

theorem mean_rank (pos : 0 < Δ (law h hp hp')) :
    mean (law h hp hp') = (M.card:ℝ) := by
  let P := law h hp hp'
  have e (k : ℕ) : Δ P - D P k = if k < M.card then Δ P else 0 := by
    unfold P
    rw [step]
    split <;> simp
  have f : (range (Fintype.card I)).filter (fun k => k < M.card) = range M.card := by
    ext k
    simp only [mem_filter,mem_range,and_iff_right_iff_imp]
    exact fun hk => hk.trans_le (card_le_univ M)
  change area P _ / Δ P = _
  unfold area
  simp only [e]
  rw [← sum_filter,f,sum_const,card_range,nsmul_eq_mul,mul_div_cancel_right₀ _ pos.ne']

theorem paired_entropy {i : I} (hi : i ∈ M) (p : ℝ) (x : Bits I) :
    atom (mass M p x) + atom (mass M p (swap i x)) =
      scale I * binary p + atom (scale I) := by
  have e : atom (scale I * p) + atom (scale I * (1-p)) = scale I * binary p + atom (scale I) := by
    rw [atom_mul,atom_mul]
    unfold binary atom
    ring
  unfold mass
  rw [marked_swap hi]
  rcases signs M x with u|u
  · rw [u,show (1+(1-2*p)*1) / 2^Fintype.card I = scale I * (1-p) by unfold scale; ring,
      show (1+(1-2*p)*(-1)) / 2^Fintype.card I = scale I * p by unfold scale; ring,add_comm]
    exact e
  · rw [u,neg_neg,show (1+(1-2*p)*1) / 2^Fintype.card I = scale I * (1-p) by unfold scale; ring,
      show (1+(1-2*p)*(-1)) / 2^Fintype.card I = scale I * p by unfold scale; ring]
    exact e

theorem entropy_deficit : Δ (law h hp hp') = 1 - binary p / log 2 := by
  obtain ⟨i,hi⟩ := h
  have e := paired_sum (fun x => atom (mass M p x)) i
  simp only [paired_entropy hi,sum_const,card_univ,nsmul_eq_mul,word_count] at e
  have sc : (2:ℝ)^Fintype.card I * scale I = 2 := mul_div_cancel₀ _ (by positivity)
  have lg : log (scale I) = log 2 - Fintype.card I * log 2 := by
    rw [scale,log_div (by norm_num) (by positivity),log_pow]
  rw [atom,lg,mul_add,← mul_assoc,sc,mul_neg,← mul_assoc,sc] at e
  rw [Δ,endpoint,H]
  simp only [law]
  have hl := (log_pos (by norm_num : (1:ℝ)<2)).ne'
  field_simp
  linarith

theorem strict_cap (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) (ne : p ≠ 1/2) :
    binary p < log 2 := by
  have u : atom p < 1/2 - p - p * log (1/2) := by
    unfold atom
    rcases hp.eq_or_lt with e|e
    · rw [← e]; norm_num
    have x : 1/2/p ≠ 1 := by
      intro h
      exact ne (by linarith [(div_eq_iff e.ne').mp h])
    have k := mul_lt_mul_of_pos_left
      (log_lt_sub_one_of_pos (div_pos (by norm_num) e) x) e
    rw [log_div (by norm_num) e.ne',mul_sub p (1/2/p),mul_div_cancel₀ _ e.ne'] at k
    linarith
  have v := tangent (sub_nonneg.mpr hp') (by norm_num : (0:ℝ)<1/2)
  have hl : log (1/2) = - log 2 := by rw [one_div,log_inv]
  rw [hl] at u v
  unfold atom at u v
  unfold binary
  linarith

theorem positive (ne : p ≠ 1/2) : 0 < Δ (law h hp hp') := by
  rw [entropy_deficit]
  exact sub_pos.mpr ((div_lt_one (log_pos (by norm_num : (1:ℝ)<2))).mpr
    (strict_cap p hp hp' ne))

theorem law_address (P : Law (Bits I)) (F : Equiv.Perm (Bits I)) (y : Bits I) :
    (push P F).p y = P.p (F.symm y) := by
  change Circulation.aggregate F P.p y = _
  have e : cell F y = {F.symm y} := by ext x; simp [cell,F.eq_symm_apply]
  rw [agg_sum,e,sum_singleton]

theorem law_iff {F : Equiv.Perm (Bits I)} {i : I} (ne : p ≠ 1/2) :
    push (law (singleton_nonempty i) hp hp') F = law h hp hp' ↔ Encodes F i M := by
  constructor
  · intro e x
    have v := congrArg (fun P : Law (Bits I) => P.p (F x)) e
    rw [law_address,Equiv.symm_apply_apply] at v
    change mass {i} p x = mass M p (F x) at v
    rw [mass,mass,div_left_inj' (by positivity)] at v
    have sig : marks {i} x = Wiring.sign (x i) := by simp [marks]
    rw [sig] at v
    exact (mul_left_cancel₀ (by intro hc; apply ne; linarith : 1 - 2*p ≠ 0) (add_left_cancel v)).symm
  · intro e
    apply law_ext
    intro y
    rw [law_address]
    change mass {i} p (F.symm y) = mass M p y
    have sig : marks {i} (F.symm y) = Wiring.sign (F.symm y i) := by simp [marks]
    rw [mass,mass,sig,e.read]

theorem exact_depth {i : I} (hi : i ∈ M) (ne : p ≠ 1/2) {b t : ℕ} (hb : 1 < b) :
    (∃ F : Equiv.Perm (Bits I), Schedule b Wiring.any t F ∧
       push (law (singleton_nonempty i) hp hp') F = law h hp hp') ↔
      Nat.clog b M.card ≤ t := by
  simp only [law_iff h hp hp' ne]
  exact Wiring.depth hb hi

theorem hyper {i : I} {F : Equiv.Perm (Bits I)} (ne : p ≠ 1/2)
    (many : 1 < M.card) (e : Encodes F i M) :
    Hyper (law (singleton_nonempty i) hp hp') F := by
  have h : M.Nonempty := card_pos.mp (by omega)
  unfold Hyper
  rw [(law_iff h hp hp' ne).mpr e]
  have pos := positive (singleton_nonempty i) hp hp' ne
  constructor
  · intro k
    rw [step,step,card_singleton]
    split_ifs with a b
    · exact le_rfl
    · exact pos.le
    · omega
    · rw [entropy_deficit,entropy_deficit]
  · refine ⟨1,many.trans_le (card_le_univ M),?_⟩
    rw [step,step,card_singleton,ite_eq_left many,ite_eq_right (lt_irrefl _)]
    exact pos

end Parity

section Line
variable {n t : ℕ} {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)

def input (n : ℕ) := law (singleton_nonempty (0 : Site n)) hp hp'

theorem line_law (i : Site n) (ne : p ≠ 1/2) :
    (∃ F : Equiv.Perm (Bits (Site n)), Schedule 2 adjacent t F ∧
      push (input hp hp' n) F = law (show (Iic i).Nonempty from ⟨i,mem_Iic.mpr le_rfl⟩) hp hp') ↔
       i.val ≤ t := by
  unfold input
  simp only [law_iff _ hp hp' ne]
  exact line_depth i

theorem line_attainment (n t : ℕ) (ne : p ≠ 1/2) :
    ∃ F : Equiv.Perm (Bits (Site n)), Schedule 2 adjacent t F ∧
      mean (push (input hp hp' n) F) = (min (n+1) (t+1) : ℕ) ∧
      (∀ q : ℝ, 0 < q → ∀ hq : q ≤ Δ (push (input hp hp' n) F),
        radius (push (input hp hp' n) F) hq = min (n+1) (t+1)) := by
  obtain ⟨F,M,w,enc,sz⟩ := line_at_time n t
  have h : M.Nonempty := card_pos.mp (by rw [sz]; omega)
  refine ⟨F,w,?_⟩
  unfold input
  rw [(law_iff h hp hp' ne).mpr enc]
  constructor
  · rw [mean_rank h hp hp' (positive h hp hp' ne),sz]
  · intro q hq bound
    rw [every_rank h hp hp' hq bound,sz]
/-- A prefix through distance t suffices to read the left boundary back,
regardless of the choices of pair gates. -/
theorem line_limit {F : Equiv.Perm (Bits (Site n))} (w : Schedule 2 adjacent t F) :
    D (push (input hp hp' n) F) (min (n+1) (t+1)) = Δ (push (input hp hp' n) F) := by
  let i : Site n := ⟨min t n,by omega⟩
  let S := Iic i
  let fill : Bits S → Bits (Site n) := fun y j => if h : j ∈ S then y ⟨j,h⟩ else false
  let g : Bits S → Bits ({0} : Finset (Site n)) := fun y _ => F.symm (fill y) 0
  have recov : Recovers F {0} S g := by
    intro x
    funext j
    have hv : j.val = 0 := mem_singleton.mp j.property
    change F.symm (fill (view S (F x))) 0 = x j.val
    rw [hv]
    have eq (a : Site n) (ha : a.val ≤ 0+t) :
        fill (view S (F x)) a = F x a := by
      have h : a ∈ S := mem_Iic.mpr (show a.val ≤ min t n by omega)
      simp [fill,h,view]
    exact (undo_prefix w 0 _ _ eq 0 le_rfl).trans (congrFun (F.symm_apply_apply x) 0)
  apply le_antisymm (at_top _ _)
  rw [invariant]
  have sz : S.card = min (n+1) (t+1) := by
    rw [show S = Iic i from rfl,Fin.card_Iic]
    unfold i
    simp
    omega
  exact ((visible (singleton_nonempty (0 : Site n)) hp hp' (Subset.refl _)).symm.le).trans
    ((Projection.transport (input hp hp' n) recov).trans (at_most _ sz.le))

end Line

end Abilitesophi.Profile
