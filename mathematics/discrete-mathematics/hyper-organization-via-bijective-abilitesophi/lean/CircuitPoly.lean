import CircuitPath
noncomputable section
namespace Abilitesophi.Poly
open Circuit Abilitesophi.Path Truncated Real Finset
open scoped InnerProductSpace ComplexConjugate
variable {D A X : Type} [Fintype D] [Fintype A]
variable {addr : X → List ℂ} {n d k : ℕ}

def Pair (addr : X → List ℂ) (n d : ℕ) (f : X → ℂ) : Prop :=
  Rep addr n d f ∧ Rep addr n d (fun x => conj (f x))
def Vec (addr : X → List ℂ) (n d : ℕ) (u : X → Space D) : Prop :=
  ∀ j, Pair addr n d (fun x => u x j)

theorem constant (addr : X → List ℂ) (n d : ℕ) (c : ℂ) :
    Pair addr n d (fun _ => c) :=
  ⟨Rep.const _ _ _ _, Rep.const _ _ _ _⟩
theorem fixed (addr : X → List ℂ) (n d : ℕ) (u : Space D) :
    Vec addr n d (fun _ => u) := fun j => constant _ _ _ (u j)
theorem raise_rep {f : X → ℂ} (hf : Rep addr n d f) (h : d ≤ k) : Rep addr n k f := by
  obtain ⟨g, hg, e⟩ := hf
  exact ⟨g, hg.raise h, e⟩
theorem raise_pair {f : X → ℂ} (hf : Pair addr n d f) (h : d ≤ k) : Pair addr n k f :=
  ⟨raise_rep hf.1 h,raise_rep hf.2 h⟩
theorem plus {f g : X → ℂ} (hf : Pair addr n d f) (hg : Pair addr n d g) :
    Pair addr n d (fun x => f x + g x) := by
  refine ⟨hf.1.add hg.1, ?_⟩
  simp only [map_add]
  exact hf.2.add hg.2
theorem times {f g : X → ℂ} (hf : Pair addr n d f) (hg : Pair addr n k g) :
    Pair addr n (d+k) (fun x => f x * g x) := by
  refine ⟨hf.1.mul hg.1, ?_⟩
  simp only [map_mul]
  exact hf.2.mul hg.2
theorem minus {f g : X → ℂ} (hf : Pair addr n d f) (hg : Pair addr n d g) :
    Pair addr n d (fun x => f x - g x) := by
  have h := times (constant addr n 0 (-1)) hg
  rw [Nat.zero_add] at h
  simpa only [neg_one_mul,sub_eq_add_neg] using plus hf h
theorem conjugate {f : X → ℂ} (hf : Pair addr n d f) :
    Pair addr n d (fun x => conj (f x)) := by
  refine ⟨hf.2, ?_⟩
  simpa using hf.1
omit [Fintype D] in
theorem total (f : D → X → ℂ) (h : ∀ j, Pair addr n d (f j)) (s : Finset D) :
    Pair addr n d (fun x => ∑ j ∈ s, f j x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using constant addr n d 0
  | @insert j s hj ih =>
    simp_rw [sum_insert hj]
    exact plus (h j) ih
theorem scalar {u v : X → Space D} (hu : Vec addr n d u) (hv : Vec addr n k v) :
    Pair addr n (d+k) (fun x => ⟪u x,v x⟫_ℂ) := by
  simp only [PiLp.inner_apply,RCLike.inner_apply]
  apply total
  intro j
  simpa only [mul_comm] using times (conjugate (hu j)) (hv j)
theorem sum_vec {u v : X → Space D} (hu : Vec addr n d u) (hv : Vec addr n d v) :
    Vec addr n d (fun x => u x + v x) := fun j => plus (hu j) (hv j)
theorem sub_vec {u v : X → Space D} (hu : Vec addr n d u) (hv : Vec addr n d v) :
    Vec addr n d (fun x => u x - v x) := fun j => minus (hu j) (hv j)
theorem scale_vec {f : X → ℂ} {u : X → Space D} (hf : Pair addr n d f) (hu : Vec addr n k u) :
    Vec addr n (d+k) (fun x => f x • u x) := fun j => times hf (hu j)
def Columns (addr : X → List ℂ) (n d : ℕ) (U : X → Gate D) : Prop :=
  ∀ u, Vec addr n d (fun x => U x u)
theorem pull {U : X → Gate D} (hu : Columns addr n d U) :
    Columns addr n d (fun x => (U x).symm) := by
  classical
  intro u j
  let e : Space D := EuclideanSpace.single j 1
  have eq (x : X) : (U x).symm u j = ⟪U x e,u⟫_ℂ := by
    rw [(U x).inner_map_eq_flip,EuclideanSpace.inner_single_left]
    simp
  simp only [eq]
  have h := scalar (hu e) (fixed addr n 0 u)
  rwa [Nat.add_zero] at h
theorem act {U : X → Gate D} (hu : Columns addr n d U)
    {v : X → Space D} (hv : Vec addr n k v) :
    Vec addr n (d+k) (fun x => U x (v x)) := by
  classical
  intro j
  let e : Space D := EuclideanSpace.single j 1
  have eq (x : X) : U x (v x) j = ⟪(U x).symm e,v x⟫_ℂ := by
    rw [(U x).symm.inner_map_eq_flip,LinearIsometryEquiv.symm_symm,
        EuclideanSpace.inner_single_left]
    simp
  simp only [eq]
  exact scalar (pull hu e) hv
theorem interleave (U : Gate D) {v : X → Space D} (hv : Vec addr n k v) :
    Vec addr n k (fun x => U (v x)) := by
  have h : Columns addr n 0 (fun _ => U) := fun u => fixed addr n 0 (U u)
  have p := act h hv
  rwa [Nat.zero_add] at p
theorem controlled {U : X → Gate D} (hu : Columns addr n d U) (m : Mode) :
    Columns addr n d (fun x => branch (U x) m) := by
  cases m with
  | idle => exact fun u => fixed _ _ _ u
  | forward => exact hu
  | reverse => exact pull hu
theorem through {U : X → Gate D} (hu : Columns addr n d U)
    (M : Machine A D) (j : ℕ) {u : X → State A D} (hv : Vec addr n k u) :
    Vec addr n (d+k) (fun x => layer M (U x) j (u x)) := by
  apply interleave (M.gate j)
  intro i
  have r : Vec addr n k (fun x => row (u x) i.1) := fun l => hv (i.1,l)
  exact act (controlled hu (M.control j i.1)) r i.2
theorem truncate {U : X → Gate D} (hu : Columns addr n 2 U)
    (M : Machine A D) (q k : ℕ) :
    Vec addr n (2*k) (fun x => Dilution.trunc M.start (path (chain M U q) x) k) := by
  induction q generalizing k with
  | zero =>
    cases k with
    | zero => exact fixed _ _ _ 0
    | succ k => exact fixed _ _ _ M.start
  | succ q ih =>
    cases k with
    | zero => exact fixed _ _ _ 0
    | succ k =>
      have b (d : ℕ) : Columns addr n d (fun _ => baseU D) :=
        fun u => fixed _ _ _ u
      have rest := through (b 0) M q (ih (k+1))
      rw [Nat.zero_add] at rest
      have delta := sub_vec (through hu M q (ih k)) (through (b 2) M q (ih k))
      rw [Nat.add_comm,← Nat.mul_succ] at delta
      exact sum_vec rest delta

theorem rotation (P : X → Plane D) (hx : Vec addr n 1 (fun x => (P x).x))
    (hy : Vec addr n 1 (fun x => (P x).y)) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    Columns addr n 2 (fun x => (P x).unitary t ht ht') := by
  intro u
  let c : ℂ := ↑(√(1-t))
  let s : ℂ := ↑(√t)
  have a := scalar hx (fixed addr n 0 u)
  have b := scalar hy (fixed addr n 0 u)
  have p := minus (times (constant addr n 0 c) a) (times (constant addr n 0 s) b)
  have q := plus (times (constant addr n 0 s) a) (times (constant addr n 0 c) b)
  exact sum_vec (sum_vec (scale_vec p hx) (scale_vec q hy))
    (sub_vec (fixed addr n 2 u) (sum_vec (scale_vec a hx) (scale_vec b hy)))

theorem probability {u : X → Space D} (hu : Vec addr n d u)
    (r : D → ℝ) (B : Set ℝ) :
    ∃ g, Rep addr n (d+d) g ∧ ∀ x, (g x).re = (Heavy.born r).amp B (u x) ^ 2 := by
  classical
  let v := fun x => Heavy.restrictOutput r B (u x)
  have h : Vec addr n d v := by
    intro i
    by_cases e : r i ∈ B
    · simpa [v,Heavy.restrictOutput,e] using hu i
    · simpa [v,Heavy.restrictOutput,e] using constant addr n d 0
  refine ⟨_,(scalar h h).1,?_⟩
  intro x
  change (⟪v x,v x⟫_ℂ).re = ‖v x‖^2
  rw [@InnerProductSpace.norm_sq_eq_re_inner ℂ]
  rfl

end Abilitesophi.Poly
