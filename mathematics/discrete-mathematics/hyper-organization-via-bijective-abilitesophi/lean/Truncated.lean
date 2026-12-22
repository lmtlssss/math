import Oracle
import Dilution

/-!
The retained part of a diluted computation. Coordinates are complex and
the sample space X is arbitrary. Only the values at actual inputs need
a polynomial extension. The final comparison uses two compatible averages.
-/

noncomputable section
namespace Abilitesophi.Truncated

open Abilitesophi.Moment Abilitesophi.Oracle Abilitesophi.Dilution

variable {X I T V : Type} [NormedAddCommGroup V]
variable {n d k : ℕ} {addr : X → List ℂ}

def Rep (addr : X → List ℂ) (n d : ℕ) (f : X → ℂ) : Prop :=
  ∃ F : List ℂ → ℂ, Degree n d F ∧ ∀ x, F (addr x) = f x

theorem Rep.const (addr : X → List ℂ) (n d : ℕ) (c : ℂ) :
    Rep addr n d (fun _ => c) := ⟨_, Degree.constant n d c, by intro; rfl⟩

theorem Rep.add {f g : X → ℂ} (hf : Rep addr n d f) (hg : Rep addr n d g) :
    Rep addr n d (fun x => f x + g x) := by
  obtain ⟨F,hF,eF⟩ := hf
  obtain ⟨G,hG,eG⟩ := hg
  exact ⟨_, hF.plus hG, fun x => congrArg₂ (· + ·) (eF x) (eG x)⟩

theorem Rep.mul {f g : X → ℂ} (hf : Rep addr n d f) (hg : Rep addr n k g) :
    Rep addr n (d+k) (fun x => f x * g x) := by
  obtain ⟨F,hF,eF⟩ := hf
  obtain ⟨G,hG,eG⟩ := hg
  exact ⟨_, hF.mul hG, fun x => congrArg₂ (· * ·) (eF x) (eG x)⟩

def collect (f : I → X → ℂ) : List I → X → ℂ
  | [], _ => 0
  | i :: is, x => f i x + collect f is x

theorem Rep.collect {f : I → X → ℂ} (hf : ∀ i, Rep addr n d (f i)) (is : List I) :
    Rep addr n d (Truncated.collect f is) := by
  induction is with
  | nil => exact Rep.const _ _ _ _
  | cons i is ih => exact (hf i).add ih

/-- A matrix representation of one term of a layer. -/
def MatrixAction (addr : X → List ℂ) (n d : ℕ) (coord : I → V → ℂ)
    (act : X → V → V) : Prop :=
  ∃ (cols : List I) (coeff : I → I → X → ℂ),
    (∀ i j, Rep addr n d (coeff i j)) ∧
    ∀ (i : I) (v : X → V) (x : X), coord i (act x (v x)) =
      collect (fun j y => coeff i j y * coord j (v y)) cols x

omit [NormedAddCommGroup V] in
theorem MatrixAction.apply {coord : I → V → ℂ} {act : X → V → V}
    (A : MatrixAction addr n d coord act) {v : X → V}
    (hv : ∀ i, Rep addr n k (fun x => coord i (v x))) (i : I) :
    Rep addr n (d+k) (fun x => coord i (act x (v x))) := by
  obtain ⟨cols,coeff,coeff_deg,eq⟩ := A
  have hr := Rep.collect (fun j => (coeff_deg i j).mul (hv j)) cols
  simpa only [eq i v] using hr

/-- The reference evolution is independent of the signed roots, and the
perturbation has degree at most two in them. -/
def Model (addr : X → List ℂ) (n : ℕ) (coord : I → V → ℂ)
    (gs : List (X → Step V)) : Prop :=
  (∀ i x y, coord i (x+y) = coord i x + coord i y) ∧
  ∀ g ∈ gs, MatrixAction addr n 0 coord (fun x => (g x).base) ∧
             MatrixAction addr n 2 coord (fun x => (g x).diff)

def path (gs : List (X → Step V)) (x : X) := gs.map (fun step => step x)

theorem trunc_degree {coord : I → V → ℂ} {gs : List (X → Step V)}
    (model : Model addr n coord gs) (u : V) (i : I) (k : ℕ) :
    Rep addr n (2*k) (fun x => coord i (trunc u (path gs x) k)) := by
  induction gs generalizing i k with
  | nil =>
    cases k with
    | zero => exact Rep.const addr n _ (coord i 0)
    | succ k => exact Rep.const addr n _ (coord i u)
  | cons g gs ih =>
    cases k with
    | zero => exact Rep.const addr n _ (coord i 0)
    | succ k =>
      have mh : Model addr n coord gs :=
        ⟨model.1, by intro a ha; exact model.2 a (by simp [ha])⟩
      obtain ⟨base,diff⟩ := model.2 g (by simp)
      have hb := MatrixAction.apply (v := fun x => trunc u (path gs x) (k+1))
        base (fun j => ih mh j (k+1)) i
      have hd := MatrixAction.apply (v := fun x => trunc u (path gs x) k)
        diff (fun j => ih mh j k) i
      rw [Nat.zero_add] at hb
      rw [Nat.add_comm, ← Nat.mul_succ] at hd
      simp only [path, List.map_cons, trunc, model.1]
      exact hb.add hd

theorem detector_rep {left right : I → V → ℂ} {gs : List (X → Step V)}
    (ml : Model addr n left gs) (mr : Model addr n right gs)
    (u : V) (rows : List I) (k : ℕ) :
    Rep addr n (2*k+2*k) (collect (fun i x =>
      left i (trunc u (path gs x) k) * right i (trunc u (path gs x) k)) rows) :=
  Rep.collect (fun i => (trunc_degree ml u i k).mul (trunc_degree mr u i k)) rows

/-- The probability average on X agrees with the normalized sign sum
under the specified stick law for tests of degree at most d. -/
def Compatible (addr : X → List ℂ) (n d : ℕ) (A : Law ℂ ℂ)
    (root : ℂ → ℂ) (E : (X → ℝ) → ℝ) : Prop :=
  ∀ F, Degree n d F →
    E (fun x => (F (addr x)).re) = (readout A n 1 root F).re / 2^(n+1)

theorem matched_means {m : ℕ} {A B : Law ℂ ℂ} {E F : (X → ℝ) → ℝ}
    {root : ℂ → ℂ} (sq : ∀ x, root x * root x = x)
    (same : Matches A B m)
    (e : Compatible addr n d A root E) (f : Compatible addr n d B root F)
    {p : X → ℂ} (rep : Rep addr n d p) (h : d ≤ 2*m) :
    E (fun i => (p i).re) = F (fun i => (p i).re) := by
  obtain ⟨P,hP,hp⟩ := rep
  have eq : readout A n 1 root P = readout B n 1 root P := by
    obtain ⟨ts,ht,et⟩ := hP
    rw [reduce_readout A 1 sq ht et, reduce_readout B 1 sq ht et]
    apply polynomial_match same
    intro t hm
    have sz := ht t hm
    exact ⟨sz.1, sz.2.trans h⟩
  have he := e P hP
  have hf := f P hP
  rw [eq] at he
  simp only [hp] at he hf
  exact he.trans hf.symm

/-- Lower bound for the diluted experiment. The full readout gap and
the representation of each input law by a phase preparation are inputs.
Equality of truncated detector means is a conclusion of the algebra. -/
theorem fejer_lower (L K : Law T ℂ) {C : ℕ → T → ℂ} {z : T → ℂ}
    {b d : ℂ} {m : ℕ} (law : Recurrence C z b d)
    (nz : ∀ t, z t ≠ 0) (c0 : ∀ t, C 0 t = 1)
    (f0 : ∀ j, j ≤ m → L.E (C j) = (↑(first m j) : ℂ) / (↑(2*m) : ℂ))
    (f1 : ∀ j, j ≤ m → K.E (C j) = (↑(second m j) : ℂ) / (↑(2*m) : ℂ))
    {a : ℂ} {root : ℂ → ℂ} (sq : ∀ x, root x * root x = x)
    {E F : (X → ℝ) → ℝ} (he : Stable E) (hf : Stable F)
    (pe : Compatible addr n (2*k+2*k) (tilt L z a) root E)
    (pf : Compatible addr n (2*k+2*k) (tilt K z a) root F)
    {c s δ ε : ℝ} (hd : 0 ≤ δ) (hc : 0 ≤ c) (hc' : c ≤ 1)
    (unit : c^2 + s^2 = 1) (moved : δ^2 = 2*(1-c)) (mass : s^2 = ε)
    {u : V} (hu : ‖u‖ ≤ 1) {f : V → ℝ} (det : Detector f)
    {gs : List (X → Step V)} (good : ∀ x, ∀ g ∈ path gs x, Good δ g)
    {left right : I → V → ℂ} (ml : Model addr n left gs) (mr : Model addr n right gs)
    (rows : List I)
    (observe : ∀ v : X → V, ∀ i,
      (collect (fun j x => left j (v x) * right j (v x)) rows i).re = f (v i)^2)
    (hk : 5 ≤ k) (cut : 2*k ≤ m+1)
    (gap : (1:ℝ)/4 ≤ |E (fun i => f (run u (path gs i)) ^ 2) -
                        F (fun i => f (run u (path gs i)) ^ 2)|) :
    (k:ℝ)^2 < 128 * (gs.length:ℝ)^2 * ε := by
  have same : Matches (tilt L z a) (tilt K z a) (m+1) := by
    apply tilt_matches L K law nz c0
    intro j hj
    rw [f0 j hj, f1 j hj, low_coefficients hj]
  have matched := matched_means sq same pe pf (detector_rep ml mr u rows k) (by omega)
  have eq := observe (fun x => trunc u (path gs x) k)
  simp only [eq] at matched
  exact diluted_lower hd hc hc' unit moved mass hu det (path gs) good gs.length k hk
    (by intro i; simp only [path, List.length_map]) he hf matched gap

end Abilitesophi.Truncated
