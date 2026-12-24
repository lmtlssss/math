import Reversal
import QbitState

/-! The ordered address of every wire and both branches of the measurement
on a nested qbit register. Encoding and decoding are inverse on all inputs. -/
noncomputable section
namespace Thread.Qbit
open qbit.coordinates

def words : (n : ℕ) → address n ≃ (Fin n → Bool)
  | 0 => { toFun := fun _ => Fin.elim0
           invFun := fun _ => ()
           left_inv := fun _ => rfl
           right_inv := fun _ => funext (fun x => Fin.elim0 x) }
  | n + 1 => (Equiv.prodCongr (Equiv.refl Bool) (words n)).trans
      (Fin.consEquiv (fun _ => Bool))

variable {n : ℕ}
def pack (f : (Fin n → Bool) → ℂ) : nested ℂ n := split n (f ∘ words n)
def unpack (t : nested ℂ n) : (Fin n → Bool) → ℂ := join n t ∘ (words n).symm

@[simp] theorem open_pack (f : (Fin n → Bool) → ℂ) : unpack (pack f) = f := by
  funext x
  simp [pack, unpack, join_split]

@[simp] theorem pack_open (t : nested ℂ n) : pack (unpack t) = t := by
  unfold pack unpack
  have h : (join n t ∘ (words n).symm) ∘ words n = join n t := by funext x; simp
  rw [h, split_join]

def applyGate (g : ((Fin n → Bool) → ℂ) → ((Fin n → Bool) → ℂ)) (t : nested ℂ n) :=
  qbit.coordinates.gate n (fun f => g (f ∘ (words n).symm) ∘ words n) t

theorem act (g : ((Fin n → Bool) → ℂ) → ((Fin n → Bool) → ℂ)) (t : nested ℂ n) :
    applyGate g t = pack (g (unpack t)) := rfl

theorem reverse (i : Fin n) (t : nested ℂ n) :
    applyGate (unbraid i) (applyGate (braid i) t) = t := by
  rw [act, act, open_pack, (braid_inverse i).1, pack_open]

def readWire (i : Fin n) (a : Bool) (t : nested ℂ n) :=
  applyGate (unbraid i) (applyGate (branch i a) (applyGate (braid i) t))

theorem restore (i : Fin n) (b a : Bool) :
    readWire i a (pack (ghz (Fin n) b)) =
      if a = b then pack (ghz (Fin n) b) else pack (fun _ => 0) := by
  simp only [readWire, act, open_pack, nondemolition]
  split <;> rfl

end Thread.Qbit
