import ThreeTails
import IsolatedSign
import Reversal

/-!
The circuit and the three-entrance walk induce the same unnormalized
measurement branch on each promised input. The mark is arbitrary.
The port geometry, sector inclusions and differential equations are
hypotheses. The clock, branch selection and recovery are conclusions.
-/
noncomputable section
open Submodule Set
namespace Thread.Tails
attribute [local instance] InnerProductSpace.complexToReal
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem one_reading {n : ℕ} (hn : 2 ≤ n) (w₀ : Fin n)
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (embed : ((ι → Bool) → ℂ) →ₗ[ℂ] E)
    (U : Fin n → ℝ → E ≃ₗᵢ[ℂ] E) (H : Fin n → E →L[ℂ] E)
    (K C : E →L[ℂ] E) (F P L : Submodule ℂ E)
    [F.HasOrthogonalProjection] [P.HasOrthogonalProjection]
    (e : Bool → Fin n → E) (a : Fin 3 → E)
    (oe : Orthonormal ℂ (e false)) (oa : Orthonormal ℂ a)
    (launch : ∀ b, embed (ghz ι b) = Clique.uniform (e b))
    (J : Interaction.Junction (generator (H w₀)) (generator K)
      (C.restrictScalars ℝ) (F.starProjection.restrictScalars ℝ))
    (bright : ∀ i, K (e false i) = Clique.coreColumn (e false) a w₀ i)
    (heads : ∀ j, K (a j) = (∑ i, e false i) - a j)
    (dark : ∀ w i, H w (e true i) = Clique.coreColumn (e true) (fun _ => 0) w i)
    (ce : ∀ i, C (e false i) = e false i) (ca : ∀ j, C (a j) = a j)
    (fe : ∀ b i, F.starProjection (e b i) = 0)
    (fa : ∀ j, F.starProjection (a j) = a j)
    (init : ∀ w z, U w 0 z = z)
    (evolve : ∀ w z t, HasDerivAt (fun t => U w t z) ((-Complex.I) • H w (U w t z)) t)
    (hF : F ≤ L)
    (hU : ∀ w t, ∀ z ∈ L, (U w t).symm z ∈ L)
    (hP : ∀ z ∈ L, P.starProjection z ∈ L)
    (hline : P ⊓ L ≤ ℂ ∙ Clique.uniform (e false))
    (hl : ∀ b, Clique.uniform (e b) ∈ P)
    (S : Fin n → E ≃ₗᵢ[ℂ] E)
    (hs : ∀ w, S w (Clique.uniform (e false)) = Clique.uniform (e false))
    (hp : ∀ w z, F.starProjection (S w z) = S w (F.starProjection z))
    (he : ∀ w t z, U w t (S w z) = S w (U w₀ t z)) :
    ∃ t ∈ Ioo 0 (crossEnd n), ∀ (w : Fin n) (i : ι) (answer b : Bool),
      Echo.echo (U w t) F (Echo.select P answer (Echo.echo (U w t) F (embed (ghz ι b)))) =
      embed (unbraid i (branch i answer (braid i (ghz ι b)))) := by
  let ψ := fun b => Clique.uniform (e b)
  have hnorm : ‖ψ false‖ = 1 := Clique.norm_uniform (by omega : 0 < n) oe
  have hc : ∃ t ∈ Ioo 0 (crossEnd n), ‖F.starProjection (U w₀ t (ψ false))‖ ^ 2 = 1 / 2 :=
    clique_threshold hn J oa bright heads ce ca (fe false) fa
      (u := fun t => U w₀ t (ψ false)) (evolve w₀ (ψ false)) (init w₀ _)
  have hd (w : Fin n) (t : ℝ) : F.starProjection (U w t (ψ true)) = 0 :=
    Isolated.bypass hn (dark w) (fe true) (u := fun r => U w r (ψ true))
      (init w _) (evolve w (ψ true)) t
  obtain ⟨t, ht, reading⟩ :=
    uniform_reading w₀ U F P L ψ hF hU hP hline hl hnorm hd S hs hp he hc
  refine ⟨t,ht,?_⟩
  intro w i answer b
  rw [nondemolition, launch]
  change Echo.echo (U w t) F (Echo.select P answer (Echo.echo (U w t) F (ψ b))) = _
  rw [reading]
  split <;> simp [ψ,launch]

end Thread.Tails
