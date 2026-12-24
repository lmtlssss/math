import Bridge
import PairGate

/-! The contact operator is the same two-wire matrix on any two labels.
Every other direction is held fixed, even for entangled input amplitudes. -/

noncomputable section
namespace Thread

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem walsh_relabel (e : κ ≃ ι) (f : (ι → Bool) → ℂ) (w : ι → Bool) :
    walsh (fun c => f (c ∘ e.symm)) (w ∘ e) = walsh f w := by
  let E := e.arrowCongr (Equiv.refl Bool)
  have he : walshScale κ = walshScale ι := by
    simp only [walshScale, Fintype.card_congr E]
  rw [walsh, walsh, he, rawWalsh, rawWalsh, ← E.sum_comp]
  congr 1
  apply Finset.sum_congr rfl
  intro c _
  change walshChar (w ∘ e) c * f (c ∘ e.symm) = walshChar w (c ∘ e.symm) * f (c ∘ e.symm)
  rw [walshChar, walshChar, ← e.prod_comp]
  simp

theorem walshGate_relabel (e : κ ≃ ι) (d f : (ι → Bool) → ℂ) (c : ι → Bool) :
    walshGate (fun w => d (w ∘ e.symm)) (fun u => f (u ∘ e.symm)) (c ∘ e) =
    walshGate d f c := by
  have he (w : κ → Bool) : walsh (fun u => f (u ∘ e.symm)) w = walsh f (w ∘ e.symm) := by
    have h := walsh_relabel e f (w ∘ e.symm)
    rwa [show (w ∘ e.symm) ∘ e = w by ext i; simp] at h
  unfold walshGate
  simp_rw [he]
  exact walsh_relabel e (fun w => d w * walsh f w) c

theorem pair_local (n q : ℕ) {i j : ι} (h : i ≠ j) (f : (ι → Bool) → ℂ) (c : ι → Bool) :
    applyPair n q {i,j} f c =
    walshGate (fun w : Fin 2 → Bool => gate n q (w 0) (w 1))
      (fun u => f (Function.update (Function.update c i (u 0)) j (u 1))) ![c i,c j] := by
  classical
  let g : Fin 2 → ι := ![i,j]
  have hg : Function.Injective g := by
    intro a b he
    fin_cases a <;> fin_cases b <;> simp [g,h,Ne.symm h] at *
  let K := {k : ι // k ∉ Set.range g}
  let e : Fin 2 ⊕ K ≃ ι :=
    (Equiv.sumCongr (Equiv.ofInjective g hg) (Equiv.refl K)).trans
      (Equiv.sumCompl (fun k => k ∈ Set.range g))
  have h0 : e (.inl 0) = i := rfl
  have h1 : e (.inl 1) = j := rfl
  have he (w : Fin 2 ⊕ K → Bool) :
      gate n q ((w ∘ e.symm) i) ((w ∘ e.symm) j) =
      gate n q ((w ∘ Sum.inl) 0) ((w ∘ Sum.inl) 1) := by
    rw [← h0, ← h1]
    simp
  have hc : (c ∘ e) ∘ Sum.inl = ![c i,c j] := by
    funext a
    fin_cases a <;> rfl
  have hf (u : Fin 2 → Bool) :
      (Sum.elim u ((c ∘ e) ∘ Sum.inr)) ∘ e.symm =
      Function.update (Function.update c i (u 0)) j (u 1) := by
    funext k
    obtain ⟨a,rfl⟩ := e.surjective k
    rw [Function.comp_apply, e.symm_apply_apply]
    cases a with
    | inl a => fin_cases a <;> simp [h0,h1,h]
    | inr a =>
      have hi : e (.inr a) ≠ i := by rw [← h0]; simp
      have hj : e (.inr a) ≠ j := by rw [← h1]; simp
      simp [hi,hj]
  rw [applyPair_gate n q h, ← walshGate_relabel e]
  simp_rw [he]
  rw [walshGate_tensor_identity (fun w : Fin 2 → Bool => gate n q (w 0) (w 1))]
  simp only [hf,hc]

end Thread
