import Moment
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
Finite weighted laws, independent repetition and concentration for stick entropy.
Only the first two split moments enter the variance estimate.
-/
noncomputable section
namespace Abilitesophi.Concentration

structure Law (Ω : Type) where
  E : (Ω → ℝ) → ℝ
  add (f g : Ω → ℝ) : E (fun t => f t + g t) = E f + E g
  scale (a : ℝ) (f : Ω → ℝ) : E (fun t => a * f t) = a * E f
  const (a : ℝ) : E (fun _ => a) = a
  mono {f g : Ω → ℝ} : (∀ t, f t ≤ g t) → E f ≤ E g

variable {Ω : Type}

def weighted [Fintype Ω] (w : Ω → ℝ) (hw : ∀ t, 0 ≤ w t)
    (hn : ∑ t, w t = 1) : Law Ω where
  E f := ∑ t, w t * f t
  add f g := by simp only [mul_add, Finset.sum_add_distrib]
  scale a f := by simp only [Finset.mul_sum, mul_left_comm a]
  const a := by rw [← Finset.sum_mul, hn, one_mul]
  mono h := Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (h t) (hw t)

def iid (L : Law Ω) : ℕ → Law (List Ω)
  | 0 => {
    E := fun f => f []
    add := fun _ _ => rfl
    scale := fun _ _ => rfl
    const := fun _ => rfl
    mono := fun h => h []
  }
  | n + 1 => {
    E := fun f => L.E fun t => (iid L n).E fun u => f (t :: u)
    add := by
      intro f g
      simp only [Law.add]
    scale := by
      intro a f
      simp only [Law.scale]
    const := by
      intro a
      simp only [Law.const]
    mono := fun h => L.mono fun t => (iid L n).mono fun u => h (t :: u)
  }

def variance (L : Law Ω) (f : Ω → ℝ) := L.E fun t => (f t - L.E f)^2

theorem shift (L : Law Ω) (f : Ω → ℝ) (a b : ℝ) :
    L.E (fun t => (a + b * f t)^2) =
      (a + b * L.E f)^2 + b^2 * variance L f := by
  have e : (fun t => (a + b * f t)^2) =
      fun t => ((a + b * L.E f)^2 +
        (2*b*(a + b * L.E f)) * (f t + (-L.E f))) + b^2 * (f t - L.E f)^2 := by
    funext t
    ring
  rw [e]
  simp only [Law.add, Law.scale, Law.const, variance]
  ring

theorem variance_le (L : Law Ω) (f : Ω → ℝ) :
    variance L f ≤ L.E (fun t => (f t)^2) := by
  have h := shift L f 0 1
  simp only [zero_add, one_mul, one_pow] at h
  linarith [sq_nonneg (L.E f)]

def S (z h : Ω → ℝ) : List Ω → ℝ
  | [] => 0
  | t :: u => h t + (1 - z t) * S z h u

theorem mean_step (L : Law Ω) (z h : Ω → ℝ) (n : ℕ) :
    (iid L (n+1)).E (S z h) =
      L.E h + (1 - L.E z) * (iid L n).E (S z h) := by
  let m := (iid L n).E (S z h)
  change L.E (fun t => (iid L n).E fun u => h t + (1 - z t) * S z h u) =
    L.E h + (1 - L.E z) * m
  simp only [Law.add, Law.const, Law.scale]
  have e : (fun t => (1 - z t) * (iid L n).E (S z h)) =
      fun t => m + (-m) * z t := by
    funext t
    unfold m
    ring
  rw [e, L.add, L.const, L.scale]
  ring

theorem mean_closed (L : Law Ω) (z h : Ω → ℝ) (b : ℝ)
    (hb : L.E h = L.E z * b) (n : ℕ) :
    (iid L n).E (S z h) = (1 - (1 - L.E z)^n) * b := by
  induction n with
  | zero =>
    change 0 = _
    ring
  | succ n ih =>
    rw [mean_step, ih, hb, pow_succ]
    ring

theorem mean_interval (L : Law Ω) (z h : Ω → ℝ) (C : ℝ)
    (hc : 0 ≤ C) (hz : ∀ t, 0 ≤ z t ∧ z t ≤ 1)
    (hh : ∀ t, 0 ≤ h t ∧ h t ≤ C * z t) (n : ℕ) :
    0 ≤ (iid L n).E (S z h) ∧ (iid L n).E (S z h) ≤ C := by
  have hz₀ := L.mono (f := fun _ => 0) (g := z) fun t => (hz t).1
  have hz₁ := L.mono (f := z) (g := fun _ => 1) fun t => (hz t).2
  have hh₀ := L.mono (f := fun _ => 0) (g := h) fun t => (hh t).1
  have hh₁ := L.mono (f := h) (g := fun t => C * z t) fun t => (hh t).2
  rw [L.const] at hz₀ hz₁ hh₀
  rw [L.scale] at hh₁
  induction n with
  | zero => exact ⟨le_refl 0, hc⟩
  | succ n ih =>
    rw [mean_step]
    constructor
    · exact add_nonneg hh₀ (mul_nonneg (sub_nonneg.mpr hz₁) ih.1)
    · nlinarith [mul_le_mul_of_nonneg_left ih.2 (sub_nonneg.mpr hz₁)]

theorem centered_le (L : Law Ω) (f : Ω → ℝ) (m : ℝ) :
    variance L f ≤ L.E (fun t => (-m + 1 * f t)^2) := by
  have e := shift L f (-m) 1
  rw [e]
  nlinarith [sq_nonneg (-m + 1 * L.E f)]

theorem variance_step (L : Law Ω) (z h : Ω → ℝ) (C : ℝ)
    (hc : 0 ≤ C) (hz : ∀ t, 0 ≤ z t ∧ z t ≤ 1)
    (hh : ∀ t, 0 ≤ h t ∧ h t ≤ C * z t) (n : ℕ) :
    variance (iid L (n+1)) (S z h) ≤ C^2 * L.E (fun t => z t ^ 2) +
      variance (iid L n) (S z h) := by
  let m := (iid L n).E (S z h)
  let V := variance (iid L n) (S z h)
  have hm : 0 ≤ m ∧ m ≤ C := mean_interval L z h C hc hz hh n
  have hv : 0 ≤ V := by
    rw [← (iid L n).const 0]
    exact (iid L n).mono fun u => sq_nonneg _
  refine (centered_le (iid L (n+1)) (S z h) m).trans ?_
  change L.E (fun t => (iid L n).E fun u =>
    (-m + 1 * (h t + (1-z t) * S z h u))^2) ≤ C^2 * L.E (fun t => z t ^ 2) + V
  rw [← L.scale, ← L.const V, ← L.add]
  apply L.mono
  intro t
  simp only [one_mul, ← add_assoc]
  rw [shift]
  change (-m + h t + (1 - z t)*m)^2 + (1-z t)^2 * V ≤ C^2 * z t^2 + V
  have a := mul_le_mul_of_nonneg_left hm.2 (hz t).1
  have b := mul_nonneg (hz t).1 hm.1
  have lo : -(C * z t) ≤ -m + h t + (1-z t)*m := by nlinarith [(hh t).1]
  have hi : -m + h t + (1-z t)*m ≤ C * z t := by nlinarith [(hh t).2]
  apply add_le_add
  · rw [← mul_pow]
    exact sq_le_sq' lo hi
  · exact mul_le_of_le_one_left hv (by nlinarith [(hz t).1, (hz t).2])

theorem variance_bound (L : Law Ω) (z h : Ω → ℝ) (C : ℝ)
    (hc : 0 ≤ C) (hz : ∀ t, 0 ≤ z t ∧ z t ≤ 1)
    (hh : ∀ t, 0 ≤ h t ∧ h t ≤ C * z t) (n : ℕ) :
    variance (iid L n) (S z h) ≤ n * C^2 * L.E (fun t => z t ^ 2) := by
  induction n with
  | zero =>
    change ((0 : ℝ) - 0)^2 ≤ _
    simp
  | succ n ih =>
    refine (variance_step L z h C hc hz hh n).trans ?_
    rw [Nat.cast_succ]
    linarith

theorem unit_tail (L : Law Ω) (f : Ω → ℝ) :
    L.E (fun t => if 1 ≤ |f t - L.E f| then 1 else 0) ≤ variance L f := by
  apply L.mono
  intro t
  split
  next h =>
    have h' := mul_self_le_mul_self (by norm_num : (0 : ℝ) ≤ 1) h
    simpa only [← sq, sq_abs, one_pow] using h'
  next => exact sq_nonneg _

def binary (z : ℝ) := -(z * Real.log z) - (1-z) * Real.log (1-z)

theorem binary_cap {N z : ℝ} (hN : 1 ≤ N) (hz : z = 0 ∨ N⁻¹ ≤ z) (hz₁ : z < 1) :
    0 ≤ binary z ∧ binary z ≤ (1 + Real.log N) * z := by
  rcases hz with rfl | hz
  · simp [binary]
  have np : 0 < N := lt_of_lt_of_le zero_lt_one hN
  have zp : 0 < z := lt_of_lt_of_le (inv_pos.mpr np) hz
  have bp : 0 < 1-z := sub_pos.mpr hz₁
  have za := Real.log_nonpos zp.le hz₁.le
  have ba := Real.log_nonpos bp.le (by linarith)
  have zl := Real.log_le_log (inv_pos.mpr np) hz
  rw [Real.log_inv] at zl
  have bl := Real.log_le_sub_one_of_pos (inv_pos.mpr bp)
  rw [Real.log_inv] at bl
  have be := mul_le_mul_of_nonneg_left bl bp.le
  rw [mul_sub, mul_inv_cancel₀ bp.ne'] at be
  unfold binary
  constructor
  · nlinarith
  · nlinarith [mul_le_mul_of_nonneg_left zl zp.le]

theorem concentration (L : Law Ω) (z : Ω → ℝ) (N : ℝ) (n : ℕ)
    (hN : 1 ≤ N) (hz : ∀ t, z t = 0 ∨ N⁻¹ ≤ z t) (hz₁ : ∀ t, z t < 1) :
    let f := S z (fun t => binary (z t))
    (iid L n).E (fun t => if 1 ≤ |f t - (iid L n).E f| then 1 else 0)
      ≤ n * (1 + Real.log N)^2 * L.E (fun t => z t ^ 2) := by
  intro f
  refine (unit_tail (iid L n) f).trans (variance_bound L z _ (1 + Real.log N)
    (by linarith [Real.log_nonneg hN]) ?_ (fun t => binary_cap hN (hz t) (hz₁ t)) n)
  intro t
  refine ⟨?_, (hz₁ t).le⟩
  rcases hz t with h | h
  · exact le_of_eq h.symm
  · exact (inv_nonneg.mpr (by linarith : 0 ≤ N)).trans h


def atom (x : ℝ) := - (x * Real.log x)

theorem atom_mul (x y : ℝ) : atom (x*y) = y * atom x + x * atom y := by
  by_cases hx : x = 0
  · simp [hx, atom]
  by_cases hy : y = 0
  · simp [hy, atom]
  unfold atom
  rw [Real.log_mul hx hy]
  ring

def entropy (xs : List ℝ) := (xs.map atom).sum

theorem stick_entropy (z : Ω → ℝ) (w : ℝ) (ts : List Ω) :
    entropy (Abilitesophi.Moment.stick w (ts.map z)) =
      atom w + w * S z (fun t => binary (z t)) ts := by
  induction ts generalizing w with
  | nil => simp [entropy, Abilitesophi.Moment.stick, S]
  | cons t ts ih =>
    change atom (w * z t) + entropy (Abilitesophi.Moment.stick (w * (1 - z t)) (ts.map z)) =
      atom w + w * (binary (z t) + (1 - z t) * S z (fun t => binary (z t)) ts)
    rw [ih, atom_mul, atom_mul]
    unfold binary atom
    ring

theorem dilute_entropy (z : Ω → ℝ) (w : ℝ) (ts : List Ω) :
    entropy ((1-w) :: Abilitesophi.Moment.stick w (ts.map z)) =
      binary w + w * S z (fun t => binary (z t)) ts := by
  change atom (1-w) + entropy (Abilitesophi.Moment.stick w (ts.map z)) = _
  rw [stick_entropy]
  unfold binary atom
  ring

theorem stable (L : Law Ω) (f g : Ω → ℝ) (b : ℝ) (h : ∀ t, |f t - g t| ≤ b) :
    |L.E f - L.E g| ≤ b := by
  have l := L.mono (f := g) (g := fun t => f t + b)
    fun t => by linarith [(abs_le.mp (h t)).1]
  have u := L.mono (f := f) (g := fun t => g t + b)
    fun t => by linarith [(abs_le.mp (h t)).2]
  rw [L.add, L.const] at l u
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Distinct centres give distinguishable acceptance means. -/
theorem gap (L K : Law Ω) (S₀ S₁ p q : Ω → ℝ) (m : ℝ)
    (sep₀ : m + 2 ≤ L.E S₀) (sep₁ : K.E S₁ + 2 ≤ m)
    (tl : L.E (fun t => if 1 ≤ |S₀ t - L.E S₀| then 1 else 0) ≤ 1/16)
    (tk : K.E (fun t => if 1 ≤ |S₁ t - K.E S₁| then 1 else 0) ≤ 1/16)
    (hp : ∀ t, 0 ≤ p t) (hq : ∀ t, q t ≤ 1)
    (yes : ∀ t, m + 1 < S₀ t → 2/3 ≤ p t)
    (no : ∀ t, S₁ t + 1 < m → q t ≤ 1/3) :
    1/4 ≤ |L.E p - K.E q| := by
  have a : L.E (fun t => 2/3 + (-2/3) * (if 1 ≤ |S₀ t - L.E S₀| then 1 else 0)) ≤ L.E p := by
    apply L.mono
    intro t
    split
    · linarith [hp t]
    next h =>
      have x := (abs_lt.mp (lt_of_not_ge h)).1
      linarith [yes t (by linarith)]
  have b : K.E q ≤ K.E (fun t => 1/3 + (2/3) * (if 1 ≤ |S₁ t - K.E S₁| then 1 else 0)) := by
    apply K.mono
    intro t
    split
    · linarith [hq t]
    next h =>
      have x := (abs_lt.mp (lt_of_not_ge h)).2
      linarith [no t (by linarith)]
  rw [L.add, L.const, L.scale] at a
  rw [K.add, K.const, K.scale] at b
  exact le_trans (by linarith : (1:ℝ)/4 ≤ L.E p - K.E q) (le_abs_self _)


/-- The original phase parameter together with the independent choice to
keep the proposed split or return zero. -/
def thinning (L : Law Ω) (z : Ω → ℝ) (a : ℝ)
    (ha : 0 < a) (hz : ∀ t, a ≤ z t) : Law (Ω × Bool) where
  E f := L.E fun t => a / z t * f (t, true) + (1 - a / z t) * f (t, false)
  add f g := by
    rw [← L.add]
    apply congrArg L.E
    funext t
    ring
  scale b f := by
    rw [← L.scale]
    apply congrArg L.E
    funext t
    ring
  const b := by
    refine Eq.trans ?_ (L.const b)
    apply congrArg L.E
    funext t
    ring
  mono h := by
    apply L.mono
    intro t
    have hp := ha.trans_le (hz t)
    exact add_le_add
      (mul_le_mul_of_nonneg_left (h (t, true)) (div_nonneg ha.le hp.le))
      (mul_le_mul_of_nonneg_left (h (t, false)) (sub_nonneg.mpr ((div_le_one hp).mpr (hz t))))

def split (z : Ω → ℝ) (p : Ω × Bool) : ℝ := if p.2 then z p.1 else 0

theorem thin_eval (L : Law Ω) (z : Ω → ℝ) (a : ℝ)
    (ha : 0 < a) (hz : ∀ t, a ≤ z t) (f : ℝ → ℝ) (hf : f 0 = 0) :
    (thinning L z a ha hz).E (fun p => f (split z p)) =
      a * L.E (fun t => f (z t) / z t) := by
  unfold thinning
  rw [← L.scale]
  apply congrArg L.E
  funext t
  simp [split, hf, div_eq_mul_inv, mul_comm, mul_left_comm]

theorem thin_first (L : Law Ω) (z : Ω → ℝ) (a : ℝ)
    (ha : 0 < a) (hz : ∀ t, a ≤ z t) :
    (thinning L z a ha hz).E (split z) = a := by
  refine (thin_eval L z a ha hz (fun x => x) rfl).trans ?_
  have h : (fun t => z t / z t) = (fun _ => (1 : ℝ)) := by
    funext t
    exact div_self (ha.trans_le (hz t)).ne'
  rw [h, L.const, mul_one]

theorem thin_second (L : Law Ω) (z : Ω → ℝ) (a : ℝ)
    (ha : 0 < a) (hz : ∀ t, a ≤ z t) :
    (thinning L z a ha hz).E (fun p => split z p ^ 2) = a * L.E z := by
  refine (thin_eval L z a ha hz (fun x => x^2) (by simp)).trans ?_
  apply congrArg (fun b => a * b)
  apply congrArg L.E
  funext t
  have hn := (ha.trans_le (hz t)).ne'
  field_simp

def score (z : Ω → ℝ) := S (split z) (fun p => binary (split z p))

theorem tilted_mean (L : Law Ω) (z : Ω → ℝ) (a : ℝ)
    (ha : 0 < a) (hz : ∀ t, a ≤ z t) (n : ℕ) :
    (iid (thinning L z a ha hz) n).E (score z) =
      (1 - (1-a)^n) * L.E (fun t => binary (z t) / z t) := by
  unfold score
  rw [mean_closed _ _ _ (L.E (fun t => binary (z t) / z t)) _ n, thin_first]
  rw [thin_first]
  exact thin_eval L z a ha hz binary (by simp [binary])

theorem tilted_tail (L : Law Ω) (z : Ω → ℝ) (N : ℝ)
    (hN : 1 ≤ N) (ha : 0 < N⁻¹) (hz : ∀ t, N⁻¹ ≤ z t) (hu : ∀ t, z t < 1)
    (n : ℕ) :
    let A := iid (thinning L z N⁻¹ ha hz) n
    A.E (fun t => if 1 ≤ |score z t - A.E (score z)| then 1 else 0)
      ≤ n * (1 + Real.log N)^2 * (N⁻¹ * L.E z) := by
  rw [← thin_second L z N⁻¹ ha hz]
  apply concentration _ _ N n hN
  · rintro ⟨t,b⟩
    cases b
    · exact Or.inl rfl
    · exact Or.inr (hz t)
  · rintro ⟨t,b⟩
    cases b
    · exact zero_lt_one
    · exact hu t


theorem iid_congr (L : Law Ω) (n : ℕ) (f g : List Ω → ℝ)
    (eq : ∀ ts : List Ω, ts.length = n → f ts = g ts) :
    (iid L n).E f = (iid L n).E g := by
  induction n generalizing f g with
  | zero => exact eq [] rfl
  | succ n ih =>
    change L.E (fun t => (iid L n).E fun u => f (t :: u)) =
      L.E (fun t => (iid L n).E fun u => g (t :: u))
    apply congrArg L.E
    funext t
    apply ih
    intro u hu
    exact eq (t :: u) (by simp [hu])

theorem tilted_gap (L K : Law Ω) (z : Ω → ℝ) (N : ℝ)
    (hN : 1 ≤ N) (ha : 0 < N⁻¹) (hz : ∀ t, N⁻¹ ≤ z t) (hu : ∀ t, z t < 1)
    (n : ℕ) (p q : List (Ω × Bool) → ℝ) (m : ℝ)
    (sep₀ : m + 2 ≤ (1 - (1-N⁻¹)^n) * L.E (fun t => binary (z t) / z t))
    (sep₁ : (1 - (1-N⁻¹)^n) * K.E (fun t => binary (z t) / z t) + 2 ≤ m)
    (tl : n * (1 + Real.log N)^2 * (N⁻¹ * L.E z) ≤ 1/16)
    (tk : n * (1 + Real.log N)^2 * (N⁻¹ * K.E z) ≤ 1/16)
    (hp : ∀ t : List (Ω × Bool), t.length = n → 0 ≤ p t)
    (hq : ∀ t : List (Ω × Bool), t.length = n → q t ≤ 1)
    (yes : ∀ t : List (Ω × Bool), t.length = n → m + 1 < score z t → 2/3 ≤ p t)
    (no : ∀ t : List (Ω × Bool), t.length = n → score z t + 1 < m → q t ≤ 1/3) :
    1/4 ≤ |(iid (thinning L z N⁻¹ ha hz) n).E p - (iid (thinning K z N⁻¹ ha hz) n).E q| := by
  rw [← tilted_mean L z N⁻¹ ha hz n] at sep₀
  rw [← tilted_mean K z N⁻¹ ha hz n] at sep₁
  let p' := fun t : List (Ω × Bool) => if t.length = n then p t else 1
  let q' := fun t : List (Ω × Bool) => if t.length = n then q t else 0
  rw [iid_congr _ n p p' (by intro t ht; simp [p', ht]),
      iid_congr _ n q q' (by intro t ht; simp [q', ht])]
  refine gap _ _ _ _ p' q' m sep₀ sep₁ ((tilted_tail L z N hN ha hz hu n).trans tl)
    ((tilted_tail K z N hN ha hz hu n).trans tk) ?_ ?_ ?_ ?_
  · intro t
    unfold p'
    split
    next e => exact hp t e
    next => exact zero_le_one
  · intro t
    unfold q'
    split
    next e => exact hq t e
    next => exact zero_le_one
  · intro t ht
    unfold p'
    split
    next e => exact yes t e ht
    next => norm_num
  · intro t ht
    unfold q'
    split
    next e => exact no t e ht
    next => norm_num

end Abilitesophi.Concentration
