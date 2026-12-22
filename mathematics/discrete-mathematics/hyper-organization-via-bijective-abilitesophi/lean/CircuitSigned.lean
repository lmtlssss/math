import CircuitPoly
import Concentration
noncomputable section
namespace Abilitesophi.Poly
open Circuit Abilitesophi.Path Truncated Real Finset
open scoped InnerProductSpace ComplexConjugate
variable {D A X : Type} [Fintype D] [Fintype A]
variable {addr : X → List ℂ} {n d k : ℕ}

theorem gap {U : X → Gate D} (hu : Columns addr n 2 U)
    (M : Machine A D) (q k m : ℕ) (B : Set ℝ)
    {E F : (X → ℝ) → ℝ} (he : Dilution.Stable E) (hf : Dilution.Stable F)
    {L K : Moment.Law ℂ ℂ} {root : ℂ → ℂ} (sq : ∀ x, root x * root x = x)
    (same : Moment.Matches L K m)
    (pe : Compatible addr n (2*k+2*k) L root E)
    (pf : Compatible addr n (2*k+2*k) K root F)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    (nearby : ∀ x, Circuit.close (U x) (baseU D) (radius t ^ 2))
    (hk : 5 ≤ k) (cut : 2*k ≤ m)
    (sep : (1:ℝ)/4 ≤ |E (fun x => (Heavy.born M.read).amp B
          (Heavy.run M.start (layer M (U x)) q) ^ 2) -
             F (fun x => (Heavy.born M.read).amp B
          (Heavy.run M.start (layer M (U x)) q) ^ 2)|) :
    (k:ℝ)^2 < 128 * (q:ℝ)^2 * t := by
  have hc : √(1-t) ≤ 1 := by simpa using sqrt_le_sqrt (show 1-t ≤ 1 by linarith)
  have det : Dilution.Detector ((Heavy.born M.read).amp B) := by
    refine ⟨fun _ => norm_nonneg _,?_, (Heavy.born M.read).lipschitz B⟩
    intro u
    have h := (Heavy.born M.read).lipschitz B u 0
    rw [(Heavy.born M.read).zero B, sub_zero, sub_zero] at h
    exact (le_abs_self _).trans h
  have hr : 0 ≤ radius t := sqrt_nonneg _
  obtain ⟨g,hg,eg⟩ := probability (truncate hu M q k) M.read B
  have hm := matched_means sq same pe pf hg (by omega)
  simp only [eg] at hm
  apply Dilution.diluted_lower hr (sqrt_nonneg _) hc
    (by rw [sq_sqrt (sub_nonneg.mpr ht'),sq_sqrt ht]; ring)
    (moved ht ht') (sq_sqrt ht) M.unit.le det _ (path_good M U _ hr nearby q)
    q k hk (path_length M U q) he hf hm
  simpa only [path_run] using sep

end Abilitesophi.Poly
end
/-! Lift a normalized signed-root list into a legal diagonal preparation. -/
noncomputable section
namespace Abilitesophi.Signed
open Circuit Abilitesophi.Poly Abilitesophi.Path Truncated Real Finset
open scoped InnerProductSpace ComplexConjugate
variable {X A : Type} [Fintype A] {n : ℕ}
theorem coordinate (j n : ℕ) (hj : j ≤ n) :
    ∃ i : Oracle.Coordinate n, ∀ xs : List ℂ, xs.length = n+1 →
       Moment.monomial i.e i.r xs = (xs[j]?).getD 0 := by
  induction n generalizing j with
  | zero =>
    have e : j = 0 := by omega
    subst j
    refine ⟨⟨[],1,rfl,rfl⟩, ?_⟩
    intro xs h
    match xs with
    | [] => simp at h
    | [x] => simp [Moment.monomial]
    | _::_::_ => simp at h
  | succ n ih =>
    cases j with
    | zero =>
      refine ⟨⟨1::List.replicate n 0, 0, by simp, ?_⟩, ?_⟩
      · simp
      · intro xs h
        cases xs with
        | nil => simp at h
        | cons a xs =>
          have eh : xs.length = n+1 := by simpa using h
          simp [Moment.monomial, Oracle.zero_powers n xs eh]
    | succ j =>
      obtain ⟨i,hi⟩ := ih j (by omega)
      refine ⟨⟨0::i.e,i.r,by simp [i.width],by simp [i.one]⟩, ?_⟩
      intro xs h
      cases xs with
      | nil => simp at h
      | cons a xs =>
        have eh : xs.length = n+1 := by simpa using h
        simp [Moment.monomial,hi xs eh]

def vec (n : ℕ) (w : List ℂ) : Space (Fin (n+1)) :=
  WithLp.toLp 2 (fun j => (w[j.val]?).getD 0)

theorem vec_poly (addr : X → List ℂ) (length : ∀ x, (addr x).length = n+1)
    (real : ∀ x, ∀ y ∈ addr x, conj y = y) :
    Vec addr n 1 (fun x => vec n (addr x)) := by
  intro j
  obtain ⟨i,hi⟩ := coordinate j.val n (by omega)
  have h : Rep addr n 1 (fun x => vec n (addr x) j) :=
    ⟨_, Oracle.component_degree (some i), fun x => hi (addr x) (length x)⟩
  refine ⟨h,?_⟩
  have e (x : X) : conj (vec n (addr x) j) = vec n (addr x) j := by
    apply real x
    have hj : j.val < (addr x).length := by rw [length]; exact j.isLt
    simp [vec,List.getElem?_eq_getElem hj]
  simp_rw [e]
  exact h

theorem vec_norm (w : List ℂ) (le : w.length = n+1)
    (mass : (w.map (fun y => ‖y‖^2)).sum = 1) :
    ‖vec n w‖^2 = 1 := by
  rw [EuclideanSpace.norm_sq_eq, ← mass]
  suffices ∀ m : ℕ, w.length = m →
      (∑ j : Fin m, ‖(w[j.val]?).getD 0‖^2) = (w.map (fun y => ‖y‖^2)).sum from
    this _ le
  rintro _ rfl
  rw [← List.ofFn_getElem_eq_map, List.sum_ofFn]
  exact Finset.sum_congr rfl fun j _ => by simp
abbrev Label (n : ℕ) := Fin (n+1)
def embed (v : Space (Label n)) : Space (Reg (Label n)) :=
  WithLp.toLp 2 (fun p => match p.1 with
    | none => 0
    | some i => if p.2 = some i then v i else 0)

theorem embed_norm (v : Space (Label n)) : ‖embed v‖^2 = ‖v‖^2 := by
  rw [EuclideanSpace.norm_sq_eq,Fintype.sum_prod_type,Fintype.sum_option,EuclideanSpace.norm_sq_eq]
  simp [embed,Fintype.sum_option]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ h
    simp [h]
  · simp

def plane (v : Space (Label n)) (hv : ‖v‖^2=1) : Plane (Reg (Label n)) where
  x := zeroKet _
  y := embed v
  xx := by rw [inner_self_eq_norm_sq_to_K,zero_norm]; simp
  yy := by
    have hz : ‖embed v‖ = 1 := (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
      (by rw [embed_norm,hv,one_pow])
    rw [inner_self_eq_norm_sq_to_K,hz]
    simp
  xy := by rw [zeroKet,EuclideanSpace.inner_single_left]; simp [embed]

theorem valid (v : Space (Label n)) (hv : ‖v‖^2=1) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    diagonal ((plane v hv).unitary t ht ht') := by
  intro i j h
  change (plane v hv).unitary t ht ht' (plane v hv).x (i,j) = _
  rw [Plane.column]
  cases i with
  | none =>
    have e : j ≠ none := Ne.symm h
    simp [Plane.spanPair,plane,embed,zeroKet,e]
  | some i =>
    simp [Plane.spanPair,plane,embed,zeroKet, Ne.symm h]

theorem poly_plane {addr : X → List ℂ} {v : X → Space (Label n)}
    (pv : Vec addr n 1 v) (hv : ∀ x, ‖v x‖^2=1) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    Columns addr n 2 (fun x => (plane (v x) (hv x)).unitary t ht ht') := by
  apply rotation _ (fixed addr n 1 (zeroKet _))
  rintro ⟨i,j⟩
  cases i with
  | none => exact constant addr n 1 0
  | some i =>
    by_cases h : j = some i
    · simpa [plane,embed,h] using pv i
    · simpa [plane,embed,h] using constant addr n 1 0

def family (addr : X → List ℂ) (len : ∀ x, (addr x).length = n+1)
    (mass : ∀ x, ((addr x).map (fun y => ‖y‖^2)).sum = 1)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (x : X) : Gate (Reg (Label n)) :=
  (plane (vec n (addr x)) (vec_norm _ (len x) (mass x))).unitary t ht ht'

theorem family_purified (addr : X → List ℂ) (len : ∀ x, (addr x).length = n+1)
    (mass : ∀ x, ((addr x).map (fun y => ‖y‖^2)).sum = 1)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (x : X) :
    purified (family addr len mass ht ht' x) :=
  diagonal_purified (valid _ _ ht ht')

theorem query_lower (addr : X → List ℂ) (len : ∀ x, (addr x).length = n+1)
    (mass : ∀ x, ((addr x).map (fun y => ‖y‖^2)).sum = 1)
    (real : ∀ x, ∀ y ∈ addr x, conj y = y)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    (M : Machine A (Reg (Label n))) (q k m : ℕ) (B : Set ℝ)
    {E F : (X → ℝ) → ℝ} (he : Dilution.Stable E) (hf : Dilution.Stable F)
    {L K : Moment.Law ℂ ℂ} {root : ℂ → ℂ} (sq : ∀ x, root x * root x = x)
    (same : Moment.Matches L K m)
    (pe : Compatible addr n (2*k+2*k) L root E)
    (pf : Compatible addr n (2*k+2*k) K root F)
    (hk : 5 ≤ k) (cut : 2*k ≤ m)
    (sep : (1:ℝ)/4 ≤ |E (fun x => (Heavy.born M.read).amp B
          (Heavy.run M.start (layer M (family addr len mass ht ht' x)) q) ^ 2) -
         F (fun x => (Heavy.born M.read).amp B
          (Heavy.run M.start (layer M (family addr len mass ht ht' x)) q) ^ 2)|) :
    (k:ℝ)^2 < 128 * (q:ℝ)^2 * t := by
  have hu : Columns addr n 2 (family addr len mass ht ht') :=
    poly_plane (vec_poly addr len real) (fun x => vec_norm _ (len x) (mass x)) ht ht'
  exact gap hu M q k m B he hf sq same pe pf ht ht'
    (fun x => near _ ht ht') hk cut sep

theorem family_mass (addr : X → List ℂ) (len : ∀ x, (addr x).length = n+1)
    (mass : ∀ x, ((addr x).map (fun y => ‖y‖^2)).sum = 1)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (x : X) :
    weight (family addr len mass ht ht' x) none = 1-t ∧
    ∀ i, weight (family addr len mass ht ht' x) (some i) = t * ‖vec n (addr x) i‖^2 := by
  let P := plane (vec n (addr x)) (vec_norm _ (len x) (mass x))
  have e : family addr len mass ht ht' x (zeroKet _) =
      P.spanPair (√(1-t)) (√t) := P.column t ht ht'
  have hd : diagonal (family addr len mass ht ht' x) := valid _ _ ht ht'
  constructor
  · rw [diagonal_weight _ hd, e]
    simp [P,Plane.spanPair,plane,zeroKet,embed,Complex.norm_real,
      Real.norm_eq_abs,sq_abs,sq_sqrt (sub_nonneg.mpr ht')]
  · intro i
    rw [diagonal_weight _ hd, e]
    simp [P,Plane.spanPair,plane,zeroKet,embed,Complex.norm_real,
      Real.norm_eq_abs,mul_pow,sq_abs,sq_sqrt ht]

theorem family_entropy (addr : X → List ℂ) (len : ∀ x, (addr x).length = n+1)
    (mass : ∀ x, ((addr x).map (fun y => ‖y‖^2)).sum = 1)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (x : X) :
    Circuit.entropy (family addr len mass ht ht' x) = Concentration.binary t +
      t * Concentration.entropy ((addr x).map (fun y => ‖y‖^2)) := by
  have e : ∑ i, ‖vec n (addr x) i‖^2 = 1 := by
    rw [← EuclideanSpace.norm_sq_eq]
    exact vec_norm _ (len x) (mass x)
  have g : ∑ i, Concentration.atom (‖vec n (addr x) i‖^2) =
      Concentration.entropy ((addr x).map (fun y => ‖y‖^2)) := by
    rw [Concentration.entropy,List.map_map]
    suffices ∀ m : ℕ, (addr x).length = m →
        (∑ j : Fin m, Concentration.atom (‖((addr x)[j.val]?).getD 0‖^2)) =
        ((addr x).map (Concentration.atom ∘ fun y => ‖y‖^2)).sum from this _ (len x)
    rintro _ rfl
    rw [← List.ofFn_getElem_eq_map, List.sum_ofFn]
    exact Finset.sum_congr rfl fun j _ => by simp
  obtain ⟨h₀,h₁⟩ := family_mass addr len mass ht ht' x
  rw [Circuit.entropy,← Finset.sum_neg_distrib]
  change (∑ i, Concentration.atom (weight _ i)) = _
  rw [Fintype.sum_option,h₀]
  simp_rw [h₁,Concentration.atom_mul,Finset.sum_add_distrib, ← Finset.sum_mul,
    ← Finset.mul_sum, e, g]
  unfold Concentration.atom Concentration.binary
  ring
end Abilitesophi.Signed