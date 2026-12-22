import FejerRate
import Truncated
import Mathlib.Analysis.SpecialFunctions.Pow.Real
noncomputable section
namespace Abilitesophi.FejerSign
open Abilitesophi.Fejer Abilitesophi.Concentration
open scoped ComplexConjugate

abbrev X := List (ℕ × Bool) × List Bool

def bit : Law Bool where
  E f := (f true + f false)/2
  add f g := by ring
  scale a f := by ring
  const a := by ring
  mono hf := by linarith [hf true, hf false]

def root (u : ℂ) : ℂ := u ^ (1/2:ℂ)
theorem sq_root (u : ℂ) : root u * root u = u := by
  rw [← sq,root,← Complex.cpow_mul_nat]
  norm_num

theorem real_root {x : ℝ} (hx : 0 ≤ x) : root (↑x) = ↑(Real.sqrt x) := by
  rw [Real.sqrt_eq_rpow,Complex.ofReal_cpow hx,root]
  push_cast
  rfl

def signed : List ℂ → List Bool → List ℂ
  | [], _ => []
  | x :: xs, [] => x :: xs
  | x :: xs, b :: bs => (if b then x else -x) :: signed xs bs

theorem sign_identity (xs : List ℂ) (F : List ℂ → ℂ) :
    (iid bit xs.length).E (fun bs => (F (signed xs bs)).re) =
      (Moment.signSum xs F).re / 2^xs.length := by
  induction xs generalizing F with
  | nil => simp [iid,Moment.signSum,signed]
  | cons x xs ih =>
    change (((iid bit xs.length).E (fun bs => (F (x :: signed xs bs)).re) +
        (iid bit xs.length).E (fun bs => (F ((-x) :: signed xs bs)).re))/2) = _
    rw [ih (fun l => F (x::l)),ih (fun l => F ((-x)::l))]
    rw [Moment.signSum,Complex.add_re,List.length_cons,pow_succ]
    ring

def Realizes (L : Law ℕ) (A : Moment.Law ℕ ℂ) : Prop :=
  ∀ f : ℕ → ℝ, (↑(L.E f):ℂ) = A.E (fun t => ↑(f t))

theorem re_law {L : Law ℕ} {A : Moment.Law ℕ ℂ} (h : Realizes L A)
    (F : ℕ → ℂ) : (A.E F).re = L.E (fun t => (F t).re) := by
  have e : F = fun t => ↑(F t).re + Complex.I * ↑(F t).im := by
    funext t
    rw [mul_comm,Complex.re_add_im]
  conv => lhs; rw [e, A.add, A.scale, ← h, ← h]
  simp

theorem thin_real {L : Law ℕ} {A : Moment.Law ℕ ℂ} (h : Realizes L A)
    {a : ℝ} (ha : 0 < a) {Z : ℕ → ℝ} (hz : ∀ t, a ≤ Z t)
    (F : ℂ → ℂ) :
    ((Moment.tilt A (fun t => ↑(Z t)) (↑a)).E F).re =
      (thinning L Z a ha hz).E (fun t => (F ↑(split Z t)).re) := by
  simp only [Moment.tilt,thinning,Complex.add_re,re_law h]
  rw [← L.const (F 0).re, ← L.add]
  apply congrArg L.E
  funext t
  simp only [split,ite_true,Bool.false_eq_true,ite_false,Complex.ofReal_zero,
    ← Complex.ofReal_div,Complex.re_ofReal_mul,Complex.sub_re]
  ring

def coords (Z : ℕ → ℝ) (ts : List (ℕ × Bool)) : List ℂ :=
  ts.map (fun t => ↑(split Z t))

theorem real_iid {L : Law ℕ} {A : Moment.Law ℕ ℂ} (h : Realizes L A)
    {a : ℝ} (ha : 0 < a) {Z : ℕ → ℝ} (hz : ∀ t, a ≤ Z t)
    (r : ℕ) (F : List ℂ → ℂ) :
    (Moment.iid (Moment.tilt A (fun t => ↑(Z t)) (↑a)) r F).re =
      (iid (thinning L Z a ha hz) r).E (fun ts => (F (coords Z ts)).re) := by
  induction r generalizing F with
  | zero => rfl
  | succ r ih =>
    rw [Moment.iid,thin_real h ha hz]
    simp only [ih, iid,coords,List.map_cons]

def pad (r : ℕ) (ts : List (ℕ × Bool)) :=
  if ts.length = r then ts else List.replicate r (0,false)

theorem pad_size (r : ℕ) (ts : List (ℕ × Bool)) : (pad r ts).length = r := by
  unfold pad
  split <;> simp_all

def raw (Z : ℕ → ℝ) (r : ℕ) (x : X) :=
  signed ((Moment.stick 1 (coords Z (pad r x.1))).map root) x.2

def avg (P : Law (ℕ × Bool)) (r : ℕ) : Law X where
  E f := (iid P r).E fun ts => (iid bit (r+1)).E fun bs => f (ts,bs)
  add f g := by simp only [Law.add]
  scale a f := by simp only [Law.scale]
  const a := by simp only [Law.const]
  mono h := (iid P r).mono fun ts => (iid bit (r+1)).mono fun bs => h (ts,bs)

theorem valid {L : Law ℕ} {A : Moment.Law ℕ ℂ} (h : Realizes L A)
    {a : ℝ} (ha : 0 < a) {Z : ℕ → ℝ} (hz : ∀ t, a ≤ Z t) (r d : ℕ) :
    Truncated.Compatible (raw Z r) r d (Moment.tilt A (fun t => ↑(Z t)) (↑a)) root
      (avg (thinning L Z a ha hz) r).E := by
  intro F _
  rw [Oracle.readout,real_iid h ha hz,div_eq_inv_mul,← Law.scale]
  apply iid_congr
  intro ts length
  have width : ((Moment.stick 1 (coords Z ts)).map root).length = r+1 := by
    simp [Moment.stick_count,coords,length]
  have e := sign_identity ((Moment.stick 1 (coords Z ts)).map root) F
  rw [width,div_eq_inv_mul] at e
  simpa only [raw,pad,length,ite_true] using e


def node (ζ : ℂ) (n : ℕ) := z ζ (n:ℝ)⁻¹
def addr (ζ : ℂ) (n : ℕ) := raw (node ζ n) (n-1)

theorem length (ζ : ℂ) (n : ℕ) (x : X) :
    (addr ζ n x).length = (n-1)+1 := by
  have s (xs : List ℂ) (bs) : (signed xs bs).length = xs.length := by
    induction xs generalizing bs with
    | nil => rfl
    | cons y ys ih =>
      cases bs
      · rfl
      · simp only [signed,List.length_cons,ih]
  simp only [addr,raw,s,List.length_map,Moment.stick_count,coords,pad_size]

theorem signed_props (xs : List ℂ) (bs : List Bool) (real : ∀ y ∈ xs, conj y = y) :
    (signed xs bs).map (fun y => ‖y‖^2) = xs.map (fun y => ‖y‖^2) ∧
    ∀ y ∈ signed xs bs, conj y = y := by
  induction xs generalizing bs with
  | nil => simp [signed]
  | cons y ys ih =>
    cases bs with
    | nil => exact ⟨rfl,real⟩
    | cons b bs =>
      obtain ⟨eq,h⟩ := ih bs (by intro z hz; exact real z (by simp [hz]))
      have e := real y (by simp)
      cases b <;> simp [signed,eq,e] <;> exact h

theorem stick_rel (xs : List ℝ) (w : ℝ) (hw : 0 ≤ w)
    (h : ∀ z ∈ xs, 0 ≤ z ∧ z ≤ 1) :
    let R := (Moment.stick (w:ℂ) (xs.map (fun z : ℝ => (z:ℂ)))).map root
    R.map (fun y => ‖y‖^2) = Moment.stick w xs ∧
      ∀ y ∈ R, conj y = y := by
  induction xs generalizing w with
  | nil => simp [Moment.stick,real_root hw,Complex.norm_real,Real.norm_eq_abs,sq_abs,Real.sq_sqrt hw]
  | cons z zs ih =>
    obtain ⟨lo,hi⟩ := h z (by simp)
    have hp := mul_nonneg hw lo
    obtain ⟨u,v⟩ := ih (w*(1-z)) (mul_nonneg hw (sub_nonneg.mpr hi))
      (fun t ht => h t (by simp [ht]))
    dsimp only
    simp only [List.map_cons,Moment.stick,← Complex.ofReal_mul,
      ← Complex.ofReal_one, ← Complex.ofReal_sub,real_root hp]
    constructor
    · rw [Complex.norm_real,Real.norm_eq_abs,sq_abs,Real.sq_sqrt hp,u]
    · intro y hy
      rcases List.mem_cons.mp hy with e|e
      · rw [e,Complex.conj_ofReal]
      · exact v y e

theorem range' {ζ : ℂ} {n : ℕ} (h : IsPrimitiveRoot ζ (8*n)) (hn : 3 ≤ n) (t : ℕ) :
    (n:ℝ)⁻¹ ≤ node ζ n t ∧ node ζ n t < 1 := by
  have u := z_span (norm1 h (by omega)) (n:ℝ)⁻¹ t
  have hl := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 3)
    (by exact_mod_cast hn : (3:ℝ) ≤ n)
  simp only [one_div] at hl
  exact ⟨u.1,u.2.trans_lt (by linarith)⟩

theorem actual {ζ : ℂ} {n : ℕ} (h : IsPrimitiveRoot ζ (8*n)) (hn : 3 ≤ n) (x : X) :
    let xs := (pad (n-1) x.1).map (split (node ζ n))
    (addr ζ n x).map (fun y => ‖y‖^2) = Moment.stick 1 xs ∧
      ∀ y ∈ addr ζ n x, conj y = y := by
  intro xs
  have hh : ∀ z ∈ xs, 0 ≤ z ∧ z ≤ 1 := by
    intro z' hz
    obtain ⟨⟨t,b⟩,_,rfl⟩ := List.mem_map.mp hz
    obtain ⟨lo,hi⟩ := range' h hn t
    cases b
    · exact ⟨le_rfl,zero_le_one⟩
    · exact ⟨(by positivity : 0 ≤ (n:ℝ)⁻¹).trans lo, hi.le⟩
  have e := stick_rel xs 1 zero_le_one hh
  simp only [Complex.ofReal_one] at e
  obtain ⟨u,v⟩ := signed_props _ x.2 e.2
  have eq : coords (node ζ n) (pad (n-1) x.1) = xs.map (fun z : ℝ => (z:ℂ)) := by
    simp [xs,coords,List.map_map,Function.comp_def]
  unfold addr raw
  rw [eq]
  exact ⟨u.trans e.1,v⟩

theorem mass {ζ : ℂ} {n : ℕ} (h : IsPrimitiveRoot ζ (8*n)) (hn : 3 ≤ n) (x : X) :
    ((addr ζ n x).map (fun y => ‖y‖^2)).sum = 1 := by
  rw [(actual h hn x).1]
  have e (xs : List ℝ) : xs.sum = Moment.total xs := by
    induction xs with
    | nil => rfl
    | cons z zs ih => rw [List.sum_cons,ih]; rfl
  rw [e,Moment.stick_mass]

theorem entropy_address {ζ : ℂ} {n : ℕ} (h : IsPrimitiveRoot ζ (8*n)) (hn : 3 ≤ n)
    (x : X) (len : x.1.length = n-1) :
    entropy ((addr ζ n x).map (fun y => ‖y‖^2)) = score (node ζ n) x.1 := by
  rw [(actual h hn x).1]
  simp [pad,len,stick_entropy,atom,score]


def value (ζ : ℂ) (n : ℕ) (x : X) :=
  entropy ((addr ζ n x).map (fun y => ‖y‖^2))

def Gap (E F : (X → ℝ) → ℝ) (Y : X → ℝ) (mid : ℝ) : Prop :=
  ∀ p : X → ℝ, (∀ x, 0 ≤ p x) → (∀ x, p x ≤ 1) →
    (∀ x, mid + 1 < Y x → 2/3 ≤ p x) →
    (∀ x, Y x + 1 < mid → p x ≤ 1/3) →
    1/4 ≤ |E p - F p|

theorem signed_gap {ζ : ℂ} {n : ℕ} (h : IsPrimitiveRoot ζ (8*n)) (hn : 2^224 ≤ n) :
    ∃ (E F : (X → ℝ) → ℝ) (A B : Moment.Law ℂ ℂ) (mid : ℝ),
    Dilution.Stable E ∧ Dilution.Stable F ∧ Moment.Matches A B (depth n+1) ∧
    (∀ d, Truncated.Compatible (addr ζ n) (n-1) d A root E) ∧
    (∀ d, Truncated.Compatible (addr ζ n) (n-1) d B root F) ∧
    Gap E F (value ζ n) mid := by
  let M := parameters hn
  have hs : 4 * depth n ≤ 8*n := M.2.1
  have hm : 0 < depth n := M.1
  have hn3 : 3 ≤ n := by omega
  have pos : 0 < (n:ℝ)⁻¹ := inv_pos.mpr (by exact_mod_cast (show 0 < n by omega))
  have base : ∀ t, (n:ℝ)⁻¹ ≤ node ζ n t := fun t => (range' h hn3 t).1
  let P := thinning (L h hm hs) (node ζ n) (n:ℝ)⁻¹ pos base
  let Q := thinning (K h hm hs) (node ζ n) (n:ℝ)⁻¹ pos base
  let E := avg P (n-1)
  let F := avg Q (n-1)
  obtain ⟨la,lb,coord,mm⟩ := Fejer.compatible h hm hs _ pos
  have eq : (fun t => (↑(node ζ n t):ℂ)) = Grid.node ζ (↑((n:ℝ)⁻¹)) := funext coord
  rw [← eq] at mm
  obtain ⟨mid, decision⟩ := large_gap hn h
  refine ⟨E.E,F.E,_,_,mid, stable E, stable F, mm,
    fun d => valid la pos base (n-1) d, fun d => valid lb pos base (n-1) d, ?_⟩
  intro p nonneg leone yes no
  let S := iid bit ((n-1)+1)
  let prob := fun t => S.E (fun bs => p (t,bs))
  apply decision prob prob
  · intro t _
    exact (S.const 0).symm.le.trans (S.mono (fun bs => nonneg (t,bs)))
  · intro t _
    exact (S.mono (f := fun bs => p (t,bs)) (g := fun _ => 1)
      (fun bs => leone (t,bs))).trans (S.const 1).le
  · intro t ht hy
    refine (S.const (2/3)).symm.le.trans ?_
    apply S.mono
    intro bs
    exact yes (t,bs) (by unfold value; rw [entropy_address h hn3 (t,bs) ht]; exact hy)
  · intro t ht hy
    refine le_trans ?_ (S.const (1/3)).le
    apply S.mono
    intro bs
    exact no (t,bs) (by unfold value; rw [entropy_address h hn3 (t,bs) ht]; exact hy)

open Dilution Truncated

theorem experiment {ζ : ℂ} {n : ℕ} (h : IsPrimitiveRoot ζ (8*n)) (hn : 2^224 ≤ n)
    {ε : ℝ} (he : 0 < ε) (he' : ε ≤ 1) {V : Type} [NormedAddCommGroup V]
    {u : V} (hu : ‖u‖ ≤ 1) {gs : List (X → Step V)}
    (good : ∀ x, ∀ g ∈ path gs x, Good (Real.sqrt (2 * (1 - Real.sqrt (1-ε)))) g)
    (decision : ∀ mid : ℝ, ∃ (f : V → ℝ) (P : X → ℂ),
      Detector f ∧
      Rep (addr ζ n) (n-1) (2*(depth n/2) + 2*(depth n/2)) P ∧
      (∀ x, (P x).re = f (trunc u (path gs x) (depth n/2)) ^ 2) ∧
      (∀ x, mid + 1 < value ζ n x → 2/3 ≤ f (run u (path gs x)) ^ 2) ∧
      (∀ x, value ζ n x + 1 < mid → f (run u (path gs x)) ^ 2 ≤ 1/3)) :
    Real.sqrt (((n:ℝ)+1)/ε) / 2^42 < (gs.length:ℝ) := by
  obtain ⟨E,F,A,B,mid,se,sf,same,ea,fb,gap⟩ := signed_gap h hn
  obtain ⟨f,P,det,rep,repEq,yes,no⟩ := decision mid
  obtain ⟨k5,cut,_⟩ := order_scale hn
  have eq := matched_means sq_root same (ea _) (fb _) rep (by omega)
  simp only [repEq] at eq
  have unit : (Real.sqrt (1-ε))^2 + (Real.sqrt ε)^2 = 1 := by
    rw [Real.sq_sqrt (by linarith),Real.sq_sqrt he.le]
    ring
  have cle : Real.sqrt (1-ε) ≤ 1 := by
    simpa using Real.sqrt_le_sqrt (show 1-ε ≤ 1 by linarith)
  have moved := Real.sq_sqrt (by linarith : 0 ≤ 2*(1-Real.sqrt (1-ε)))
  have g := gap (fun x => f (run u (path gs x)) ^ 2) (fun _ => sq_nonneg _)
    (fun x => pow_le_one₀ (det.1 _) ((det.2.1 _).trans (unit_run hu _ (good x)))) yes no
  apply query_scale hn he
  exact diluted_lower (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) cle
    unit moved (Real.sq_sqrt he.le) hu det (path gs) good gs.length (depth n/2)
    k5 (by intro x; simp only [path,List.length_map]) se sf eq g

end Abilitesophi.FejerSign
