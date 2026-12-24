import Interaction
import CliquePlane
import ReversibleEcho

/-! A single witness for both signs and all marked vertices of a
permutation-symmetric family. The geometric input is stated intrinsically,
so the region beyond the entrances need not have a prescribed basis. -/
noncomputable section
open Submodule Set
namespace Thread.Tails
attribute [local instance] InnerProductSpace.complexToReal
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {n : ℕ}

def generator (K : E →L[ℂ] E) : E →L[ℝ] E :=
  ((-Complex.I) • K).restrictScalars ℝ

theorem threshold (hn : 2 ≤ n) (F C K : E →L[ℂ] E) (A : E →L[ℝ] E)
    (J : Interaction.Junction A (generator K) (C.restrictScalars ℝ) (F.restrictScalars ℝ))
    (x y h : E) (u : ℝ → E)
    (hu : ∀ t, HasDerivAt u (A (u t)) t) (h0 : u 0 = x)
    (hx : K x = x + (↑(Real.sqrt (↑n - 1)) : ℂ) • y + (↑(Real.sqrt (3 * ↑n)) : ℂ) • h)
    (hy : K y = (↑(Real.sqrt (↑n - 1)) : ℂ) • x - y)
    (hh : K h = (↑(Real.sqrt (3 * ↑n)) : ℂ) • x - h)
    (fx : F x = 0) (fy : F y = 0) (fh : F h = h) (hnorm : ‖h‖ = 1)
    (hc : ∀ t, C (Cut.path n K x t) = Cut.path n K x t) :
    ∃ t ∈ Ioo 0 (crossEnd n), ‖F (u t)‖ ^ 2 = 1 / 2 := by
  have hg : ∀ t, HasDerivAt (Cut.path n K x) (generator K (Cut.path n K x t)) t :=
    Cut.deriv_path hn hx hy hh
  have ha : ∀ t ∈ Icc 0 (crossEnd n),
      ‖(F.restrictScalars ℝ) (Cut.path n K x t)‖ = cutAmp n t :=
    fun _ ht => Cut.head_norm hn hx fx fy fh hnorm ht
  have cmp := Interaction.compare J hn hu hg (h0.trans (Cut.path_zero n K x).symm) hc ha
  have cont : Continuous u := continuous_iff_continuousAt.mpr fun t => (hu t).continuousAt
  apply half_crossing hn (F.continuous.comp cont).norm.continuousOn
  · simp [h0, fx]
  · exact (cmp _ ⟨(crossEnd_pos hn).le, le_rfl⟩).trans_eq (returnBound_end hn)

omit [CompleteSpace E] in
theorem uniform_reading {ι : Type*} (w₀ : ι)
    (U : ι → ℝ → E ≃ₗᵢ[ℂ] E)
    (F P L : Submodule ℂ E) [F.HasOrthogonalProjection] [P.HasOrthogonalProjection]
    (ψ : Bool → E) (hF : F ≤ L)
    (hU : ∀ w t, ∀ z ∈ L, (U w t).symm z ∈ L)
    (hP : ∀ z ∈ L, P.starProjection z ∈ L)
    (hline : P ⊓ L ≤ ℂ ∙ ψ false)
    (hl : ∀ b, ψ b ∈ P) (hnorm : ‖ψ false‖ = 1)
    (hd : ∀ w t, F.starProjection (U w t (ψ true)) = 0)
    (S : ι → E ≃ₗᵢ[ℂ] E)
    (hs : ∀ w, S w (ψ false) = ψ false)
    (hp : ∀ w z, F.starProjection (S w z) = S w (F.starProjection z))
    (he : ∀ w t z, U w t (S w z) = S w (U w₀ t z))
    (hc : ∃ t ∈ Ioo 0 (crossEnd n), ‖F.starProjection (U w₀ t (ψ false))‖ ^ 2 = 1/2) :
    ∃ t ∈ Ioo 0 (crossEnd n), ∀ w a b,
      Echo.echo (U w t) F (Echo.select P a (Echo.echo (U w t) F (ψ b))) =
        if a = b then ψ b else 0 := by
  obtain ⟨t, ht, heq⟩ := hc
  refine ⟨t, ht, fun w => ?_⟩
  apply Echo.recover (U w t) F P L hF (hU w t) hP ψ hline hl hnorm (hd w t)
  rw [← hs w, he, hp, LinearIsometryEquiv.norm_map, heq]

theorem clique_threshold (hn : 2 ≤ n) {F C K : E →L[ℂ] E} {A : E →L[ℝ] E}
    (J : Interaction.Junction A (generator K) (C.restrictScalars ℝ) (F.restrictScalars ℝ))
    {e : Fin n → E} {a : Fin 3 → E} {w : Fin n} (oa : Orthonormal ℂ a)
    (hcore : ∀ i, K (e i) = Clique.coreColumn e a w i)
    (hhead : ∀ j, K (a j) = (∑ i, e i) - a j)
    (ce : ∀ i, C (e i) = e i) (ca : ∀ j, C (a j) = a j)
    (fe : ∀ i, F (e i) = 0) (fa : ∀ j, F (a j) = a j)
    {u : ℝ → E} (hu : ∀ t, HasDerivAt u (A (u t)) t) (h0 : u 0 = Clique.uniform e) :
    ∃ t ∈ Ioo 0 (crossEnd n), ‖F (u t)‖ ^ 2 = 1 / 2 := by
  obtain ⟨hx,hy,hh⟩ := Clique.reduction hn hcore hhead
  exact threshold hn F C K A J _ _ _ u hu h0 hx hy hh
    (Clique.uniform_zero fe) (Clique.transverse_zero fe w) (Clique.uniform_fixed fa)
    (Clique.norm_uniform (by decide) oa) (Clique.retained hn hcore ce ca)

end Thread.Tails

