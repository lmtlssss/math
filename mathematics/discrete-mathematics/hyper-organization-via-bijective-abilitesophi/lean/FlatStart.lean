import Marked

/-! The marked rotation starts at the input-independent uniform vector.
The single probability p applies simultaneously to every marked subset. -/
noncomputable section
namespace Abilitesophi.Marked
open Real Finset
variable {Ω : Type} [Fintype Ω]

theorem population (f : Ω → Bool) :
    (Fintype.card Ω:ℝ) = (count f true:ℝ) + count f false := by
  simpa using split f 1 1

def chosen (ratio : ℝ) := ⌊π/(4*arcsin (√ratio))⌋₊

theorem flat (f : Ω → Bool) (h : 0 < count f true)
    (h' : count f true ≤ count f false) :
    ∃ (q : ℕ) (p : ℝ), q = chosen ((count f true:ℝ) / (Fintype.card Ω:ℝ)) ∧
      (q:ℝ) * √((count f true:ℝ) / (Fintype.card Ω:ℝ)) ≤ π/4 ∧
      1/2 ≤ p ∧ p ≤ 1 ∧
      ∀ s : Finset Ω, (∀ i ∈ s, f i = true) →
        ∑ i ∈ s, (run f (fun _ => 1 / √(Fintype.card Ω:ℝ)) q i)^2 =
          p * (s.card / (count f true:ℝ)) := by
  let m := (count f true:ℝ)
  let n := (count f false:ℝ)
  let N := (Fintype.card Ω:ℝ)
  have total : N = m+n := population f
  have hm : 0 < m := by unfold m; exact_mod_cast h
  have hmn : m ≤ n := by unfold m n; exact_mod_cast h'
  have hn := hm.trans_le hmn
  have hN : 0 < N := by linarith
  let t := √(m/N)
  let θ := arcsin t
  have ht : 0 < t := sqrt_pos.mpr (div_pos hm hN)
  have sq : t^2 = m/N := sq_sqrt (div_pos hm hN).le
  have upper : t ≤ sin (π/4) := by
    rw [sin_pi_div_four]
    apply (sq_le_sq₀ ht.le (by positivity)).mp
    rw [sq,div_pow,sq_sqrt (by norm_num),div_le_iff₀ hN]
    linarith
  have tr : sin θ = t := sin_arcsin (by linarith) (upper.trans (sin_le_one _))
  have bound : θ ≤ π/4 :=
    (arcsin_le_arcsin upper).trans_eq (arcsin_sin (by linarith [pi_pos]) (by linarith [pi_pos]))
  have low : 0 < θ := arcsin_pos.mpr ht
  have sr : sin θ = √m / √N := tr.trans (sqrt_div hm.le N)
  have cr : cos θ = √n / √N := by
    rw [show θ = arcsin t from rfl,cos_arcsin,sq,← sqrt_div hn.le]
    congr 1
    field_simp
    linarith
  have v : (fun _ : Ω => 1 / √N) = state f (√m) (√n) θ := by
    funext i
    rw [state,sr,cr]
    cases f i <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> field_simp
  obtain ⟨q,eq,budget,success⟩ := rounds θ low bound
  rw [tr] at budget
  let φ := (2*(q:ℝ)+1)*θ
  refine ⟨q,sin φ ^ 2,eq,budget,success,?_,?_⟩
  · exact (le_add_of_nonneg_right (sq_nonneg (cos φ))).trans_eq (sin_sq_add_cos_sq φ)
  · intro s marked
    have ha : (count f true:ℝ) = (√m)^2 := (sq_sqrt hm.le).symm
    have hb : (count f false:ℝ) = (√n)^2 := (sq_sqrt hn.le).symm
    change ∑ i ∈ s, (run f (fun _ => 1/√N) q i)^2 = _
    rw [v,amplify f θ (sqrt_pos.mpr hm) (sqrt_pos.mpr hn) ha hb]
    exact distribution f (sqrt_pos.mpr hm) ha s marked

end Abilitesophi.Marked
