import RaysFacts
import Agreement
import Launch
import QbitRead
import RaysAdjoint

/-! The same single clock compares the two procedures for every register length.
The time quantifier precedes the choice of number of wires, wire, sign and answer. -/
noncomputable section
namespace Thread.Rays
open Submodule Set Tails
variable {n : ℕ}

def rayBasis (n : ℕ) : HilbertBasis (Tails.Address n) ℂ (Space n) :=
  HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ _)

def launch (n : ℕ) (b : Bool) := Clique.uniform (e (n:=n) b)
def start (n : ℕ) := Launch.plane (e (n:=n))
def W (w : Fin n) (t : ℝ) := Echo.echo (evolution (H w) (selfAdjoint_H w) t) (F n)
def recover (w : Fin n) (t : ℝ) (a b : Bool) :=
  W w t (Echo.select (Launch.plane (e (n:=n))) a (W w t (launch n b)))

theorem bright_dark (i j : Fin n) : inner ℂ (e true i) (e false j) = 0 := by
  simp [inner_e_e]

theorem heads_sector (n : ℕ) : F n ≤ Launch.sector (e (n:=n)) := by
  apply span_le.mpr
  rintro _ ⟨j,rfl⟩
  exact Launch.orth _ fun i => inner_e_a true i j

def sameReading (n : ℕ) (t : ℝ) :=
  ∀ (w : Fin n) (r : ℕ) (i : Fin r) (a b : Bool),
    recover w t a b =
      Launch.embed (e (n:=n)) (Fin r)
        (Qbit.unpack (Qbit.readWire i a (Qbit.pack (ghz (Fin r) b)))) ∧
    recover w t a b = if a = b then launch n b else 0

theorem every_register {t : ℝ} (h : ∀ (w : Fin n) (a b : Bool),
    recover w t a b = if a = b then launch n b else 0) : sameReading n t := by
  intro w r i a b
  let _ : Nonempty (Fin r) := ⟨i⟩
  refine ⟨?_,h w a b⟩
  rw [h, Qbit.restore]
  split
  · rw [Qbit.open_pack,Launch.send]; rfl
  · rw [Qbit.open_pack]
    exact (map_zero (Launch.embed (e (n:=n)) (Fin r))).symm

end Thread.Rays
