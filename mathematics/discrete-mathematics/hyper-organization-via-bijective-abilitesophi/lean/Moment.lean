import Std

/-!
Algebra of the two phase laws. The integer coefficients below are the
Fourier coefficients multiplied by 2m. The analytic inputs are the values
of the cosine moments and the cosine product identity. The scalar field
is arbitrary. A law here is a linear functional, so finite weighted sums
are included. Only linearity is used and no positivity is asserted.
-/

namespace Abilitesophi.Moment

open Lean.Grind

/-- Half the atom at angle zero plus half the order-m Fejér law. -/
def first (m j : Nat) := m + (m - j)

/-- The order-2m Fejér law. -/
def second (m j : Nat) := 2 * m - j

theorem low_coefficients {m j : Nat} (h : j ≤ m) :
    first m j = second m j := by
  unfold first second
  omega

theorem high_coefficients {m j : Nat} (hm : 0 < m) (h : m < j) :
    second m j < first m j := by
  unfold first second
  omega

structure Law (T R : Type) [Field R] where
  E : (T → R) → R
  sub (f g : T → R) : E (fun t => f t - g t) = E f - E g
  scale (b : R) (f : T → R) : E (fun t => b * f t) = b * E f

variable {T R : Type} [Field R]

theorem Law.add (L : Law T R) (f g : T → R) :
    L.E (fun t => f t + g t) = L.E f + L.E g := by
  have h : (fun t => f t + g t) = (fun t => f t - (-1) * g t) := by
    funext t
    grind
  rw [h, L.sub f (fun t => (-1) * g t), L.scale]
  grind

/-- The frequency next to j on the low side. cos(-t) = cos t. -/
def prev : Nat → Nat
  | 0 => 1
  | k + 1 => k

/-- Multiplying a cosine by z(t)=u−2v cos t moves by at most one mode. -/
def Recurrence (C : Nat → T → R) (z : T → R) (u v : R) : Prop :=
  ∀ j t, z t * C j t = u * C j t - v * (C (j+1) t + C (prev j) t)

theorem shift (L : Law T R) {C : Nat → T → R} {z : T → R} {u v : R}
    (law : Recurrence C z u v) (k j : Nat) :
    L.E (fun t => z t ^ (k+1) * C j t) =
    u * L.E (fun t => z t ^ k * C j t) -
    v * (L.E (fun t => z t ^ k * C (j+1) t) +
         L.E (fun t => z t ^ k * C (prev j) t)) := by
  rw [← L.add, ← L.scale, ← L.scale, ← L.sub]
  apply congrArg L.E
  funext t
  rw [Semiring.pow_succ, Semiring.mul_assoc, law]
  grind

theorem harmonics_to_powers (L K : Law T R) {C : Nat → T → R}
    {z : T → R} {u v : R} {m : Nat} (law : Recurrence C z u v)
    (eq : ∀ j, j ≤ m → L.E (C j) = K.E (C j))
    (k j : Nat) (h : k + j ≤ m) :
    L.E (fun t => z t ^ k * C j t) = K.E (fun t => z t ^ k * C j t) := by
  induction k generalizing j with
  | zero =>
    simp only [Semiring.pow_zero, Semiring.one_mul]
    exact eq j (by omega)
  | succ k ih =>
    have hp : prev j ≤ j + 1 := by cases j <;> simp [prev] <;> omega
    rw [shift L law, shift K law, ih j (by omega),
        ih (j+1) (by omega), ih (prev j) (by omega)]

/-- At t keep z(t) with weight a/z(t). Put the balance at zero. -/
def tilt (L : Law T R) (z : T → R) (a : R) : Law R R where
  E f := f 0 + L.E (fun t => (a / z t) * (f (z t) - f 0))
  sub f g := by
    have h : (fun t => a / z t * (f (z t) - g (z t) - (f 0 - g 0))) =
        (fun t => a / z t * (f (z t) - f 0) - a / z t * (g (z t) - g 0)) := by
      funext t
      grind
    rw [h, L.sub]
    grind
  scale b f := by
    have h : (fun t => a / z t * (b * f (z t) - b * f 0)) =
        (fun t => b * (a / z t * (f (z t) - f 0))) := by
      funext t
      grind
    rw [h, L.scale]
    grind

theorem tilted_moment (L : Law T R) (z : T → R) (nz : ∀ t, z t ≠ 0)
    (a : R) (k : Nat) :
    (tilt L z a).E (fun x => x ^ (k+1)) = a * L.E (fun t => z t ^ k) := by
  change (0 : R) ^ (k+1) + L.E (fun t =>
    (a / z t) * (z t ^ (k+1) - (0 : R) ^ (k+1))) = _
  have h0 : (0 : R) ^ (k+1) = 0 := by rw [Semiring.pow_succ, Semiring.mul_zero]
  rw [h0, Semiring.add_comm, Semiring.add_zero, ← L.scale]
  apply congrArg L.E
  funext t
  rw [Field.div_eq_mul_inv, Semiring.pow_succ]
  have h := Field.mul_inv_cancel (nz t)
  grind

theorem tilted_unit (L : Law T R) (z : T → R) (a : R) :
    (tilt L z a).E (fun x => x ^ (0 : Nat)) = 1 := by
  have hs : L.E (fun _ => (0 : R)) = 0 := by
    simpa only [Semiring.zero_mul] using L.scale 0 (fun _ => 1)
  change (0 : R) ^ (0 : Nat) + L.E (fun t =>
    (a / z t) * (z t ^ (0 : Nat) - (0 : R) ^ (0 : Nat))) = _
  have h1 : (1 : R) - 1 = 0 := by grind
  simp only [Semiring.pow_zero, h1, Semiring.mul_zero, hs, Semiring.add_zero]

def Matches (A B : Law R R) (m : Nat) : Prop :=
  ∀ i : Nat, i ≤ m → A.E (fun x => x ^ i) = B.E (fun x => x ^ i)

theorem tilt_matches (L K : Law T R) {C : Nat → T → R} {z : T → R}
    {u v : R} {m : Nat} (law : Recurrence C z u v)
    (nz : ∀ t, z t ≠ 0) (c0 : ∀ t, C 0 t = 1)
    (eq : ∀ j, j ≤ m → L.E (C j) = K.E (C j)) (a : R) :
    Matches (tilt L z a) (tilt K z a) (m+1) := by
  intro i hi
  cases i with
  | zero => rw [tilted_unit, tilted_unit]
  | succ k =>
    rw [tilted_moment L z nz, tilted_moment K z nz]
    have h := harmonics_to_powers L K law eq k 0 (by omega)
    simp only [c0, Semiring.mul_one] at h
    rw [h]

/-- Mixed powers of the fraction allocated now and the fraction kept. -/
def mixed (A : Law R R) (i j : Nat) : R :=
  A.E (fun x => x ^ i * (1 - x) ^ j)

theorem mixed_step (A : Law R R) (i j : Nat) :
    mixed A i (j+1) = mixed A i j - mixed A (i+1) j := by
  unfold mixed
  rw [← A.sub]
  apply congrArg A.E
  funext x
  rw [Semiring.pow_succ, Semiring.pow_succ]
  grind

theorem mixed_matches {A B : Law R R} {m : Nat} (eq : Matches A B m)
    (i j : Nat) (h : i + j ≤ m) : mixed A i j = mixed B i j := by
  induction j generalizing i with
  | zero =>
    simp only [mixed, Semiring.pow_zero, Semiring.mul_one]
    exact eq i (by omega)
  | succ j ih =>
    rw [mixed_step, mixed_step, ih i (by omega), ih (i+1) (by omega)]

/-- The final coordinate is all the mass still unallocated. -/
def stick (w : R) : List R → List R
  | [] => [w]
  | z :: zs => w * z :: stick (w * (1-z)) zs

def total : List R → R
  | [] => 0
  | x :: xs => x + total xs

theorem stick_mass (w : R) (zs : List R) : total (stick w zs) = w := by
  induction zs generalizing w with
  | nil => simp only [stick, total, Semiring.add_zero]
  | cons z zs ih =>
    simp only [stick, total, ih]
    grind

theorem stick_count (w : R) (zs : List R) :
    (stick w zs).length = zs.length + 1 := by
  induction zs generalizing w with
  | nil => rfl
  | cons z zs ih => simp only [stick, List.length_cons, ih]

/-- r is the exponent of the last coordinate. -/
def monomial : List Nat → Nat → List R → R
  | [], r, [x] => x ^ r
  | i :: e, r, x :: xs => x ^ i * monomial e r xs
  | _, _, _ => 0

/-- Independent repetitions of a one-coordinate expectation. -/
def iid (A : Law R R) : Nat → (List R → R) → R
  | 0, f => f []
  | n+1, f => A.E (fun z => iid A n (fun zs => f (z :: zs)))

theorem iid_scale (A : Law R R) (n : Nat) (c : R) (f : List R → R) :
    iid A n (fun zs => c * f zs) = c * iid A n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    simp only [iid, ih, A.scale]

def factors (A : Law R R) : List Nat → Nat → R
  | [], _ => 1
  | i :: e, r => mixed A i (e.sum+r) * factors A e r

theorem joint_factorization (A : Law R R) (e : List Nat) (r : Nat) (w : R) :
    iid A e.length (fun zs => monomial e r (stick w zs)) =
      w ^ (e.sum + r) * factors A e r := by
  induction e generalizing w with
  | nil => simp only [List.length_nil, iid, stick, monomial, List.sum_nil,
      Nat.zero_add, factors, Semiring.mul_one]
  | cons i e ih =>
    simp only [List.length_cons, iid, stick, monomial, iid_scale, ih,
      List.sum_cons, Nat.add_assoc, factors, mixed]
    rw [CommSemiring.mul_comm (A.E _) (factors A e r), ← Semiring.mul_assoc, ← A.scale]
    apply congrArg A.E
    funext z
    rw [CommSemiring.mul_pow, CommSemiring.mul_pow, Semiring.pow_add]
    grind

theorem factors_match {A B : Law R R} {m : Nat} (eq : Matches A B m)
    (e : List Nat) (r : Nat) (h : e.sum + r ≤ m) :
    factors A e r = factors B e r := by
  induction e with
  | nil => rfl
  | cons i e ih =>
    rw [List.sum_cons] at h
    rw [factors, factors, mixed_matches eq i (e.sum+r) (by omega), ih (by omega)]

theorem stick_matches {A B : Law R R} {m : Nat} (eq : Matches A B m)
    (e : List Nat) (r : Nat) (w : R) (h : e.sum + r ≤ m) :
    iid A e.length (fun zs => monomial e r (stick w zs)) =
    iid B e.length (fun zs => monomial e r (stick w zs)) := by
  rw [joint_factorization, joint_factorization, factors_match eq e r h]

attribute [local instance] Semiring.natCast

/-- Identical expected joint monomials for the two nested preparations.
The assumptions specify the two phase laws and the cosine recurrence.
The number of splits and terminal exponent are free. -/
theorem fejer_stick_moments (L K : Law T R) {C : Nat → T → R} {z : T → R}
    {u v : R} {m : Nat} (law : Recurrence C z u v)
    (nz : ∀ t, z t ≠ 0) (c0 : ∀ t, C 0 t = 1)
    (f0 : ∀ j, j ≤ m → L.E (C j) = (↑(first m j) : R) / (↑(2*m) : R))
    (f1 : ∀ j, j ≤ m → K.E (C j) = (↑(second m j) : R) / (↑(2*m) : R))
    (a w : R) (e : List Nat) (r : Nat) (h : e.sum + r ≤ m+1) :
    iid (tilt L z a) e.length (fun zs => monomial e r (stick w zs)) =
    iid (tilt K z a) e.length (fun zs => monomial e r (stick w zs)) := by
  apply stick_matches (m := m+1) _ e r w h
  apply tilt_matches L K law nz c0
  intro j hj
  rw [f0 j hj, f1 j hj, low_coefficients hj]


/-- The unnormalised sum over all independent choices of signs. -/
def signSum : List R → (List R → R) → R
  | [], f => f []
  | x :: xs, f => signSum xs (fun ys => f (x :: ys)) +
                  signSum xs (fun ys => f ((-x) :: ys))

theorem signSum_scale (xs : List R) (c : R) (f : List R → R) :
    signSum xs (fun ys => c * f ys) = c * signSum xs f := by
  induction xs generalizing f with
  | nil => rfl
  | cons x xs ih =>
    simp only [signSum, ih, Semiring.left_distrib]

theorem signSum_add (xs : List R) (f g : List R → R) :
    signSum xs (fun ys => f ys + g ys) = signSum xs f + signSum xs g := by
  induction xs generalizing f g with
  | nil => rfl
  | cons x xs ih =>
    simp only [signSum, ih]
    grind

def pairWeight (R : Type) [Field R] (k : Nat) : R :=
  if k % 2 = 0 then 2 else 0

theorem evenPower (x : R) (k : Nat) :
    x ^ (2*k) = (x*x) ^ k := by
  induction k with
  | zero => simp only [Nat.mul_zero, Semiring.pow_zero]
  | succ k ih =>
    rw [Nat.mul_succ, Semiring.pow_add, ih, Semiring.pow_succ (x*x) k,
        Semiring.pow_succ x 1, Semiring.pow_one]

theorem signed_power (x : R) (k : Nat) :
    x ^ k + (-x) ^ k = pairWeight R k * (x*x) ^ (k/2) := by
  have h : (-x)*(-x) = x*x := by grind
  unfold pairWeight
  split
  next he =>
    have hp : x ^ k = (x*x) ^ (k/2) := by
      rw [← evenPower]
      congr 1
      omega
    have hn : (-x) ^ k = (x*x) ^ (k/2) := by
      rw [← h, ← evenPower]
      congr 1
      omega
    rw [hp, hn]
    grind
  next ho =>
    have hp : x ^ k = (x*x) ^ (k/2) * x := by
      calc
        _ = x ^ (2*(k/2)+1) := by congr 1; omega
        _ = _ := by rw [Semiring.pow_succ, evenPower]
    have hn : (-x) ^ k = (x*x) ^ (k/2) * (-x) := by
      calc
        _ = (-x) ^ (2*(k/2)+1) := by congr 1; omega
        _ = _ := by rw [Semiring.pow_succ, evenPower, h]
    rw [hp, hn]
    grind

def signWeight (R : Type) [Field R] : List Nat → Nat → R
  | [], r => pairWeight R r
  | i :: e, r => pairWeight R i * signWeight R e r

def halves (e : List Nat) := e.map (fun i => i/2)

theorem sign_monomial (xs : List R) (e : List Nat) (r : Nat)
    (width : xs.length = e.length + 1) :
    signSum xs (monomial e r) = signWeight R e r *
      monomial (halves e) (r/2) (xs.map (fun x => x*x)) := by
  induction e generalizing xs with
  | nil =>
    match xs with
    | [] => simp at width
    | [_] => exact signed_power _ _
    | _ :: _ :: _ => simp at width
  | cons i e ih =>
    cases xs with
    | nil => simp at width
    | cons x xs =>
      have hw : xs.length = e.length + 1 := by simpa only [List.length_cons, Nat.succ.injEq] using width
      simp only [signSum, monomial, signSum_scale, ih xs hw, signWeight,
        halves, List.map_cons]
      rw [← Semiring.right_distrib, signed_power]
      grind

theorem half_degree (e : List Nat) : 2*(halves e).sum ≤ e.sum := by
  induction e with
  | nil => simp [halves]
  | cons i e ih =>
    change 2*((i/2) :: halves e).sum ≤ (i :: e).sum
    rw [List.sum_cons, List.sum_cons]
    omega

/-- A term in the signed root variables. -/
structure Term (R : Type) where
  c : R
  e : List Nat
  r : Nat

def eval : List (Term R) → List R → R
  | [], _ => 0
  | t :: ts, xs => t.c * monomial t.e t.r xs + eval ts xs

/-- Polynomial in squared coordinates after summing the signs. -/
def reduced : List (Term R) → List R → R
  | [], _ => 0
  | t :: ts, xs =>
    (t.c * signWeight R t.e t.r) * monomial (halves t.e) (t.r/2) xs + reduced ts xs

theorem sign_polynomial (xs : List R) (ts : List (Term R))
    (width : ∀ t ∈ ts, xs.length = t.e.length + 1) :
    signSum xs (eval ts) = reduced ts (xs.map (fun x => x*x)) := by
  induction ts with
  | nil =>
    change signSum xs (fun _ => 0) = 0
    simpa only [Semiring.zero_mul] using signSum_scale xs (0 : R) (fun _ => 1)
  | cons t ts ih =>
    have w : xs.length = t.e.length + 1 := width t (by simp)
    have z := ih (by intro q h; exact width q (by simp [h]))
    change signSum xs (fun ys => t.c * monomial t.e t.r ys + eval ts ys) = _
    rw [signSum_add xs _ (eval ts), signSum_scale xs t.c (monomial t.e t.r),
      sign_monomial xs _ _ w, z, reduced, Semiring.mul_assoc]

theorem iid_add (A : Law R R) (n : Nat) (f g : List R → R) :
    iid A n (fun zs => f zs + g zs) = iid A n f + iid A n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih => simp only [iid, ih, A.add]

theorem polynomial_match {A B : Law R R} {m : Nat} (eq : Matches A B m)
    (ts : List (Term R)) (n : Nat) (w : R)
    (size : ∀ t ∈ ts, t.e.length = n ∧ t.e.sum + t.r ≤ 2*m) :
    iid A n (fun zs => reduced ts (stick w zs)) =
    iid B n (fun zs => reduced ts (stick w zs)) := by
  induction ts with
  | nil =>
    have zero (L : Law R R) : iid L n (fun _ => 0) = 0 := by
      simpa only [Semiring.zero_mul] using iid_scale L n 0 (fun _ => 1)
    exact (zero A).trans (zero B).symm
  | cons t ts ih =>
    have ht := size t (by simp)
    have htail := ih (by intro q h; exact size q (by simp [h]))
    have d : (halves t.e).sum + t.r/2 ≤ m := by
      have := half_degree t.e
      omega
    have h := stick_matches eq (halves t.e) (t.r/2) w d
    have len : (halves t.e).length = n := by simp only [halves, List.length_map, ht.left]
    rw [len] at h
    simp only [reduced, iid_add, iid_scale, h, htail]

theorem fejer_signed_polynomial (L K : Law T R) {C : Nat → T → R} {z : T → R}
    {u v : R} {m : Nat} (law : Recurrence C z u v)
    (nz : ∀ t, z t ≠ 0) (c0 : ∀ t, C 0 t = 1)
    (f0 : ∀ j, j ≤ m → L.E (C j) = (↑(first m j) : R) / (↑(2*m) : R))
    (f1 : ∀ j, j ≤ m → K.E (C j) = (↑(second m j) : R) / (↑(2*m) : R))
    (a w : R) (ts : List (Term R)) (n : Nat)
    (size : ∀ t ∈ ts, t.e.length = n ∧ t.e.sum + t.r ≤ 2*(m+1)) :
    iid (tilt L z a) n (fun zs => reduced ts (stick w zs)) =
    iid (tilt K z a) n (fun zs => reduced ts (stick w zs)) := by
  apply polynomial_match _ ts n w size
  apply tilt_matches L K law nz c0
  intro j hj
  rw [f0 j hj, f1 j hj, low_coefficients hj]

end Abilitesophi.Moment
