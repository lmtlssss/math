import Moment

/-!
Finite linear networks over signed coordinates. The entries of a query
layer have degree at most two. Initial states and the selected outputs
are independent of the coordinates. The two networks in the detector
can represent an amplitude and its complex conjugate on real inputs.
-/

namespace Abilitesophi.Oracle

open Lean.Grind
open Abilitesophi.Moment

variable {R : Type} [Field R] {I T : Type}

theorem sum_exponents (e f : List Nat) (h : e.length = f.length) :
    (List.zipWith (· + ·) e f).sum = e.sum + f.sum := by
  induction e generalizing f with
  | nil => cases f <;> simp_all
  | cons i e ih =>
    cases f with
    | nil => simp at h
    | cons j f =>
      have len : e.length = f.length := by simpa using h
      rw [List.zipWith_cons_cons, List.sum_cons, ih f len, List.sum_cons, List.sum_cons]
      omega

theorem multiply_monomials (e f : List Nat) (r s : Nat) (xs : List R)
    (h : e.length = f.length) (width : xs.length = e.length + 1) :
    monomial (List.zipWith (· + ·) e f) (r+s) xs =
    monomial e r xs * monomial f s xs := by
  induction e generalizing f xs with
  | nil =>
    cases f with
    | cons => simp at h
    | nil =>
      match xs with
      | [] => simp at width
      | [_] => exact Semiring.pow_add _ _ _
      | _ :: _ :: _ => simp at width
  | cons i e ih =>
    cases f with
    | nil => simp at h
    | cons j f =>
      cases xs with
      | nil => simp at width
      | cons x xs =>
        have hf : e.length = f.length := by simpa using h
        have hx : xs.length = e.length + 1 := by simpa using width
        rw [List.zipWith_cons_cons, monomial, monomial, monomial, ih f xs hf hx,
          Semiring.pow_add]
        grind

def times (p q : Term R) : Term R :=
  ⟨p.c * q.c, List.zipWith (· + ·) p.e q.e, p.r + q.r⟩

def Size (ps : List (Term R)) (n d : Nat) : Prop :=
  ∀ p ∈ ps, p.e.length = n ∧ p.e.sum + p.r ≤ d

theorem times_size {p : Term R} {qs : List (Term R)} {n d k : Nat}
    (hp : p.e.length = n ∧ p.e.sum + p.r ≤ d) (hq : Size qs n k) :
    Size (qs.map (times p)) n (d+k) := by
  intro term ht
  obtain ⟨q, hmem, rfl⟩ := List.mem_map.mp ht
  obtain ⟨h₁,h₂⟩ := hq q hmem
  simp only [times, List.length_zipWith, sum_exponents p.e q.e (hp.1.trans h₁.symm),
    hp.1, h₁, Nat.min_self]
  exact ⟨True.intro, by omega⟩

theorem times_eval (p : Term R) {qs : List (Term R)} {n k : Nat}
    (hp : p.e.length = n) (hq : Size qs n k) (xs : List R)
    (width : xs.length = n + 1) :
    eval (qs.map (times p)) xs = p.c * monomial p.e p.r xs * eval qs xs := by
  induction qs with
  | nil => simp only [List.map_nil, eval, Semiring.mul_zero]
  | cons q qs ih =>
    have h := (hq q (by simp)).1
    have ht : Size qs n k := by intro t hm; exact hq t (by simp [hm])
    rw [List.map_cons, eval, eval, ih ht]
    unfold times
    rw [multiply_monomials p.e q.e p.r q.r xs (hp.trans h.symm) (by omega)]
    grind

theorem append_eval (ps qs : List (Term R)) (xs : List R) :
    eval (ps ++ qs) xs = eval ps xs + eval qs xs := by
  induction ps with
  | nil => rw [List.nil_append, eval, Semiring.add_comm, Semiring.add_zero]
  | cons p ps ih =>
    rw [List.cons_append, eval, eval, ih, Semiring.add_assoc]

omit [Field R] in
theorem append_size {ps qs : List (Term R)} {n d : Nat}
    (hp : Size ps n d) (hq : Size qs n d) : Size (ps ++ qs) n d := by
  intro t ht
  exact (List.mem_append.mp ht).elim (hp t) (hq t)

def Degree (n d : Nat) (f : List R → R) : Prop :=
  ∃ ps, Size ps n d ∧ ∀ xs, xs.length = n+1 → f xs = eval ps xs

theorem Degree.zero (n d : Nat) : Degree n d (fun _ : List R => (0 : R)) := by
  exact ⟨[], by intro p h; simp at h, by intro xs _; rfl⟩

theorem Degree.plus {n d : Nat} {f g : List R → R}
    (hf : Degree n d f) (hg : Degree n d g) :
    Degree n d (fun xs => f xs + g xs) := by
  obtain ⟨ps,hp,ep⟩ := hf
  obtain ⟨qs,hq,eq⟩ := hg
  refine ⟨ps ++ qs, append_size hp hq, ?_⟩
  intro xs h
  simp only [append_eval, ep xs h, eq xs h]

theorem product_degree (ps qs : List (Term R)) {n d k : Nat}
    (hp : Size ps n d) (hq : Size qs n k) :
    Degree n (d+k) (fun xs => eval ps xs * eval qs xs) := by
  induction ps with
  | nil =>
    simp only [eval, Semiring.zero_mul]
    exact Degree.zero _ _
  | cons p ps ih =>
    have ht : Size ps n d := by intro t hm; exact hp t (by simp [hm])
    have h := hp p (by simp)
    have z : Degree n (d+k) (fun xs => p.c * monomial p.e p.r xs * eval qs xs) := by
      refine ⟨qs.map (times p), times_size h hq, ?_⟩
      intro xs width
      exact (times_eval p h.1 hq xs width).symm
    simp only [eval, Semiring.right_distrib]
    exact z.plus (ih ht)

theorem Degree.mul {n d k : Nat} {f g : List R → R}
    (hf : Degree n d f) (hg : Degree n k g) :
    Degree n (d+k) (fun xs => f xs * g xs) := by
  obtain ⟨ps,hp,ep⟩ := hf
  obtain ⟨qs,hq,eq⟩ := hg
  obtain ⟨ts,ht,et⟩ := product_degree ps qs hp hq
  refine ⟨ts,ht,?_⟩
  intro xs h
  simp only [ep xs h, eq xs h]
  exact et xs h

theorem zero_powers (n : Nat) (xs : List R) (width : xs.length = n+1) :
    monomial (List.replicate n 0) 0 xs = 1 := by
  induction n generalizing xs with
  | zero =>
    match xs with
    | [] => simp at width
    | [_] => exact Semiring.pow_zero _
    | _ :: _ :: _ => simp at width
  | succ n ih =>
    cases xs with
    | nil => simp at width
    | cons x xs =>
      have h : xs.length = n+1 := by simpa using width
      rw [List.replicate_succ, monomial, Semiring.pow_zero, Semiring.one_mul, ih xs h]

theorem Degree.constant (n d : Nat) (c : R) : Degree n d (fun _ => c) := by
  refine ⟨[⟨c, List.replicate n 0, 0⟩], ?_, ?_⟩
  · intro t h
    obtain rfl := List.mem_singleton.mp h
    clear h
    have hs : (List.replicate n (0 : Nat)).sum = 0 := by
      induction n with
      | zero => rfl
      | succ n ih => rw [List.replicate_succ, List.sum_cons, Nat.zero_add, ih]
    simp [hs]
  · intro xs h
    simp only [eval, zero_powers n xs h, Semiring.mul_one, Semiring.add_zero]

def combine (f : I → List R → R) : List I → List R → R
  | [], _ => 0
  | i :: is, xs => f i xs + combine f is xs

theorem Degree.combine {n d : Nat} {f : I → List R → R}
    (hf : ∀ i, Degree n d (f i)) (is : List I) :
    Degree n d (Oracle.combine f is) := by
  induction is with
  | nil => exact Degree.zero n d
  | cons i is ih => exact (hf i).plus ih

/-- A list of columns to sum over and the matrix coefficients for one layer. -/
structure Layer (I R : Type) where
  cols : List I
  entry : I → I → List R → R

def run (init : I → R) : List (Layer I R) → I → List R → R
  | [], i, _ => init i
  | a :: tail, i, xs =>
    combine (fun j ys => a.entry i j ys * run init tail j ys) a.cols xs

def Admissible (n : Nat) (as : List (Layer I R)) : Prop :=
  ∀ a ∈ as, ∀ i j, Degree n 2 (a.entry i j)

theorem network_degree {n : Nat} (as : List (Layer I R))
    (h : Admissible n as) (init : I → R) (i : I) :
    Degree n (2*as.length) (run init as i) := by
  induction as generalizing i with
  | nil => exact Degree.constant _ _ _
  | cons a as ih =>
    have ht : Admissible n as := by
      intro b hb
      exact h b (by simp [hb])
    rw [List.length_cons, Nat.mul_succ, Nat.add_comm]
    exact Degree.combine (fun j => (h a (by simp) i j).mul (ih ht j)) a.cols

def detector (rows : List I) (as bs : List (Layer I R)) (u v : I → R) :
    List R → R :=
  combine (fun i xs => run u as i xs * run v bs i xs) rows

theorem detector_degree {n : Nat} {as bs : List (Layer I R)}
    (ha : Admissible n as) (hb : Admissible n bs) (rows : List I) (u v : I → R) :
    Degree n (2*as.length + 2*bs.length) (detector rows as bs u v) :=
  Degree.combine (fun i => (network_degree as ha u i).mul (network_degree bs hb v i)) rows

theorem iid_congr (A : Law R R) (n : Nat) (f g : List R → R)
    (eq : ∀ xs, xs.length = n → f xs = g xs) :
    iid A n f = iid A n g := by
  induction n generalizing f g with
  | zero => exact eq [] rfl
  | succ n ih =>
    rw [iid, iid]
    apply congrArg A.E
    funext x
    apply ih
    intro xs h
    exact eq (x :: xs) (by simp [h])

theorem signs_congr (xs : List R) (f g : List R → R)
    (eq : ∀ ys, ys.length = xs.length → f ys = g ys) :
    signSum xs f = signSum xs g := by
  induction xs generalizing f g with
  | nil => exact eq [] rfl
  | cons x xs ih =>
    rw [signSum, signSum]
    have h : ∀ b, signSum xs (fun ys => f (b::ys)) = signSum xs (fun ys => g (b::ys)) := by
      intro b
      apply ih
      intro ys h
      exact eq (b :: ys) (by simp [h])
    rw [h x, h (-x)]

/-- Full sign sum on square roots of the random vector. The same number of
signs occurs under either law, so no normalization factor is needed. -/
def readout (A : Law R R) (n : Nat) (w : R) (root : R → R) (f : List R → R) :=
  iid A n (fun zs => signSum ((stick w zs).map root) f)

theorem reduce_readout (A : Law R R) {n d : Nat} (w : R)
    {root : R → R} (sq : ∀ x, root x * root x = x)
    {f : List R → R} {ps : List (Term R)} (hp : Size ps n d)
    (eq : ∀ xs, xs.length = n+1 → f xs = eval ps xs) :
    readout A n w root f = iid A n (fun zs => reduced ps (stick w zs)) := by
  apply iid_congr
  intro zs hz
  have len : ((stick w zs).map root).length = n+1 := by
    rw [List.length_map, stick_count, hz]
  have h : ∀ t ∈ ps, ((stick w zs).map root).length = t.e.length + 1 := by
    intro t ht
    rw [len, (hp t ht).1]
  have e : (fun x => x*x) ∘ root = id := by
    funext x
    exact sq x
  rw [signs_congr _ f (eval ps) (by rw [len]; exact eq),
      sign_polynomial _ ps h, List.map_map, e, List.map_id]

theorem indistinguishable {A B : Law R R} {m n : Nat}
    (matched : Matches A B m) {root : R → R} (sq : ∀ x, root x * root x = x)
    (w : R) (rows : List I) {as bs : List (Layer I R)}
    (ha : Admissible n as) (hb : Admissible n bs) (u v : I → R)
    (budget : as.length + bs.length ≤ m) :
    readout A n w root (detector rows as bs u v) =
    readout B n w root (detector rows as bs u v) := by
  obtain ⟨ps, hp, eq⟩ := detector_degree ha hb rows u v
  rw [reduce_readout A w sq hp eq, reduce_readout B w sq hp eq]
  apply polynomial_match matched
  intro t ht
  have h := hp t ht
  exact ⟨h.1, by omega⟩

attribute [local instance] Semiring.natCast

theorem fejer_network (L K : Law T R) {C : Nat → T → R} {z : T → R}
    {b c : R} {m n : Nat} (law : Recurrence C z b c)
    (nz : ∀ t, z t ≠ 0) (c0 : ∀ t, C 0 t = 1)
    (f0 : ∀ j, j ≤ m → L.E (C j) = (↑(first m j) : R) / (↑(2*m) : R))
    (f1 : ∀ j, j ≤ m → K.E (C j) = (↑(second m j) : R) / (↑(2*m) : R))
    {root : R → R} (sq : ∀ x, root x * root x = x)
    (a w : R) (rows : List I) {as bs : List (Layer I R)}
    (ha : Admissible n as) (hb : Admissible n bs) (u v : I → R)
    (budget : as.length + bs.length ≤ m+1) :
    readout (tilt L z a) n w root (detector rows as bs u v) =
    readout (tilt K z a) n w root (detector rows as bs u v) := by
  apply indistinguishable _ sq w rows ha hb u v budget
  apply tilt_matches L K law nz c0
  intro j hj
  rw [f0 j hj, f1 j hj, low_coefficients hj]


/-- Each exponent list of total weight one selects a single signed root.
The extra index is the initial coordinate of the preparation. -/
structure Coordinate (n : Nat) where
  e : List Nat
  r : Nat
  width : e.length = n
  one : e.sum + r = 1
  deriving DecidableEq

variable {n : Nat}

def component : Option (Coordinate n) → List R → R
  | none, _ => 0
  | some i, xs => monomial i.e i.r xs

theorem component_degree (i : Option (Coordinate n)) :
    Degree n 1 (component i : List R → R) := by
  cases i with
  | none => exact Degree.zero _ _
  | some i =>
    refine ⟨[⟨1, i.e, i.r⟩], ?_, ?_⟩
    · intro t ht
      obtain rfl := List.mem_singleton.mp ht
      exact ⟨i.width, Nat.le_of_eq i.one⟩
    · intro xs _
      simp only [component, eval, Semiring.one_mul, Semiring.add_zero]

theorem Degree.raise {d k : Nat} {f : List R → R} (hf : Degree n d f)
    (h : d ≤ k) : Degree n k f := by
  obtain ⟨ps,hp,ep⟩ := hf
  refine ⟨ps, ?_, ep⟩
  intro t hm
  exact ⟨(hp t hm).1, Nat.le_trans (hp t hm).2 h⟩

theorem Degree.smul {d : Nat} {f : List R → R} (hf : Degree n d f)
    (c : R) : Degree n d (fun xs => c * f xs) := by
  have h := (Degree.constant n 0 c).mul hf
  rwa [Nat.zero_add] at h

def initial : Option (Coordinate n) → R
  | none => 1
  | some _ => 0

/-- I + (c−1)(hhᵀ+xxᵀ) + s(xhᵀ−hxᵀ), with h the initial vector
and x the signed root vector. Switching s to −s gives the reverse.
The coefficient argument works for any c and s. -/
def rotation (c s : R) (cols : List (Option (Coordinate n))) :
    Layer (Option (Coordinate n)) R where
  cols := cols
  entry i j xs :=
    ((if i = j then 1 else 0) + (c-1) * (initial i * initial j)) +
    (c-1) * (component i xs * component j xs) +
    (s * initial j) * component i xs +
    ((-s) * initial i) * component j xs

theorem rotation_degree (c s : R) (cols : List (Option (Coordinate n)))
    (i j : Option (Coordinate n)) : Degree n 2 ((rotation c s cols).entry i j) := by
  have hi := component_degree (R := R) i
  have hj := component_degree (R := R) j
  exact (((Degree.constant n 2 ((if i = j then 1 else 0) + (c-1) * (initial i * initial j))).plus
    ((hi.mul hj).smul (c-1))).plus
    ((hi.smul (s * initial j)).raise (by decide))).plus
    ((hj.smul ((-s) * initial i)).raise (by decide))

/-- An arbitrary pair of fixed linear maps before and after the read. -/
def surround (a : Layer I R) (pre post : I → I → R) :
    Layer I R where
  cols := a.cols
  entry i j xs := combine (fun k ys => post i k *
    combine (fun l zs => pre l j * a.entry k l zs) a.cols ys) a.cols xs

theorem surround_degree {a : Layer I R} (pre post : I → I → R)
    (ha : ∀ i j, Degree n 2 (a.entry i j)) (i j : I) :
    Degree n 2 ((surround a pre post).entry i j) := by
  exact Degree.combine (fun k =>
    (Degree.combine (fun l => (ha k l).smul (pre l j)) a.cols).smul (post i k)) a.cols

end Abilitesophi.Oracle
