import Distinguish

/-!
# One reversible change of basis for collision and observation

The selected wire holds the full parity. Reading it yields the GHZ sign.
Applying diag(1,-i) to it and reversing the basis change implements the
full-contact gate at the second tuning. Every contact coin preserves its
probability law before the directional shift.
-/

noncomputable section
namespace Thread

variable {ι α : Type} [Fintype ι] [DecidableEq ι]

def decode (i : ι) (f : (ι → Bool) → ℂ) : (ι → Bool) → ℂ :=
  walsh f ∘ (parityWire i).symm

def encode (i : ι) (g : (ι → Bool) → ℂ) : (ι → Bool) → ℂ :=
  walsh (g ∘ parityWire i)

@[simp] theorem encode_decode (i : ι) (f : (ι → Bool) → ℂ) :
    encode i (decode i f) = f := by
  have h : decode i f ∘ parityWire i = walsh f := by
    funext w
    simp [decode]
  rw [encode, h, walsh_twice]

@[simp] theorem decode_encode (i : ι) (g : (ι → Bool) → ℂ) :
    decode i (encode i g) = g := by
  funext y
  simp [decode, encode]

theorem decode_norm (i : ι) (f : (ι → Bool) → ℂ) :
    (∑ y, ‖decode i f y‖^2) = ∑ c, ‖f c‖^2 := by
  exact ((parityWire i).symm.sum_comp (fun w => ‖walsh f w‖^2)).trans (walsh_norm f)

theorem decode_ghz (i : ι) (minus : Bool) :
    decode i (ghz ι minus) = readout i minus := rfl

def readSignal (i : ι) (answer : Bool) (f : (ι → Bool) → ℂ) : ℝ :=
  ∑ y : ι → Bool, if y i = answer then ‖decode i f y‖^2 else 0

theorem readSignal_ghz (i : ι) (minus answer : Bool) :
    readSignal i answer (ghz ι minus) = if answer = minus then 1 else 0 :=
  perfect_readout i minus answer

variable [DecidableEq α]

/-- A collision changes only the phase of each individual decoder amplitude. -/
theorem decode_collision (n q : ℕ) (x : ι → α) (i : ι) (f : (ι → Bool) → ℂ)
    (y : ι → Bool) :
    decode i (coin n q x f) y = coinPhase n q x ((parityWire i).symm y) * decode i f y :=
  coin_spec n q x f _

theorem decoder_preserved (n q : ℕ) (x : ι → α) (i : ι) (answer : Bool)
    (f : (ι → Bool) → ℂ) :
    readSignal i answer (coin n q x f) = readSignal i answer f := by
  simp only [readSignal, decode_collision, norm_mul, coinPhase_norm, one_mul]

theorem contact_readout (n q : ℕ) (x : ι → α) (i : ι) (minus answer : Bool) :
    readSignal i answer (coin n q x (ghz ι minus)) = if answer = minus then 1 else 0 := by
  rw [decoder_preserved, readSignal_ghz]

theorem coin_decoder {n : ℕ} (hn : 3 ≤ n) (hcard : Fintype.card ι = n)
    (a : α) (i : ι) (f : (ι → Bool) → ℂ) :
    coin n 2 (fun _ : ι => a) f = encode i (wirePhase i (decode i f)) :=
  abilitesophi_parity hn hcard a i f

theorem decode_full {n : ℕ} (hn : 3 ≤ n) (hcard : Fintype.card ι = n)
    (a : α) (i : ι) (f : (ι → Bool) → ℂ) :
    decode i (coin n 2 (fun _ : ι => a) f) = wirePhase i (decode i f) := by
  rw [coin_decoder hn hcard a i, decode_encode]

end Thread
