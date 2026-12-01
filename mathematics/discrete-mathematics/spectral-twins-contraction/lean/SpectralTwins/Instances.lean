import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic

/-!
# Theorems S1 and S2: Certified Spectral-Smith Collision and Opposite Boolean Counts

Formalizes Rooke Alan Poole's Spectral Twin Benchmark (`PST-009-U` and `PST-009-S`),
certifying strict cubic degree regularity, exact rational similarity `P_i⁻¹ B_i P_i = J_PST`
and identical Gram characteristic polynomials `charpoly(AU * AUᵀ) = charpoly(AS * ASᵀ)`,
explicit integer unimodular Smith normal form multipliers in `GL_9(ℤ)`, direct unimodular
equivalence `L_US * AU * R_US = AS`, opposite Boolean exact-one counts (`0` and `1`),
the six-clause contradiction core of `AU`, and invariant-summary insufficiency.
-/

namespace SpectralTwins

open scoped BigOperators Matrix

def AU : Matrix (Fin 9) (Fin 9) ℤ := ![
  ![1, 1, 0, 0, 0, 0, 0, 1, 0],
  ![0, 1, 0, 1, 0, 1, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 1, 1, 1],
  ![0, 0, 1, 0, 1, 0, 0, 0, 1],
  ![1, 0, 0, 0, 0, 0, 0, 1, 1],
  ![0, 0, 0, 0, 1, 1, 1, 0, 0],
  ![0, 0, 1, 0, 0, 1, 1, 0, 0],
  ![0, 1, 1, 1, 0, 0, 0, 0, 0],
  ![1, 0, 0, 1, 1, 0, 0, 0, 0]
]

def AUNat : Fin 9 → Fin 9 → ℕ := ![
  ![1, 1, 0, 0, 0, 0, 0, 1, 0],
  ![0, 1, 0, 1, 0, 1, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 1, 1, 1],
  ![0, 0, 1, 0, 1, 0, 0, 0, 1],
  ![1, 0, 0, 0, 0, 0, 0, 1, 1],
  ![0, 0, 0, 0, 1, 1, 1, 0, 0],
  ![0, 0, 1, 0, 0, 1, 1, 0, 0],
  ![0, 1, 1, 1, 0, 0, 0, 0, 0],
  ![1, 0, 0, 1, 1, 0, 0, 0, 0]
]

def LU : Matrix (Fin 9) (Fin 9) ℤ := ![
  ![1, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 1, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 1, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 1, 0, 0, 0, 0, 0],
  ![-1, 1, 0, 0, 1, 0, 0, 0, 0],
  ![0, 0, -1, -1, 0, 1, 0, 0, 0],
  ![0, 0, 0, 1, 0, -1, 1, 0, 0],
  ![0, 1, 1, -1, 0, 1, -2, -1, 0],
  ![1, 1, 1, 1, -2, -2, 1, -2, 1]
]

def LUinv : Matrix (Fin 9) (Fin 9) ℤ := ![
  ![1, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 1, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 1, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 1, 0, 0, 0, 0, 0],
  ![1, -1, 0, 0, 1, 0, 0, 0, 0],
  ![0, 0, 1, 1, 0, 1, 0, 0, 0],
  ![0, 0, 1, 0, 0, 1, 1, 0, 0],
  ![0, 1, 0, 0, 0, -1, -2, -1, 0],
  ![1, -1, 0, 1, 2, -1, -5, -2, 1]
]

def RU : Matrix (Fin 9) (Fin 9) ℤ := ![
  ![1, -1, 0, 0, 1, 0, -1, -1, -2],
  ![0, 1, 0, 0, -1, 0, 1, 0, -2],
  ![0, 0, 0, 0, 0, 0, 0, 0, 1],
  ![0, 0, 0, 0, 1, -1, -3, -1, 1],
  ![0, 0, 0, 1, 0, 0, -1, 0, 1],
  ![0, 0, 0, 0, 0, 1, 2, 1, 1],
  ![0, 0, 1, 0, 0, 0, -1, -1, -2],
  ![0, 0, 0, 0, 0, 0, 0, 1, 4],
  ![0, 0, 0, 0, 0, 0, 1, 0, -2]
]

def RUinv : Matrix (Fin 9) (Fin 9) ℤ := ![
  ![1, 1, 0, 0, 0, 0, 0, 1, 0],
  ![0, 1, 0, 1, 0, 1, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 1, 1, 1],
  ![0, 0, 1, 0, 1, 0, 0, 0, 1],
  ![0, 0, 0, 1, 0, 1, 0, 0, 1],
  ![0, 0, -1, 0, 0, 1, 0, -1, -2],
  ![0, 0, 2, 0, 0, 0, 0, 0, 1],
  ![0, 0, -4, 0, 0, 0, 0, 1, 0],
  ![0, 0, 1, 0, 0, 0, 0, 0, 0]
]

def PU : Matrix (Fin 9) (Fin 9) ℤ := ![
  ![1, 1, -1, 1, -1, -3, -1, -3, -13],
  ![1, -1, -1, 1, 1, 3, -1, -3, -13],
  ![1, -1, -1, 1, -1, -3, 1, 3, 13],
  ![1, 0, 2, 1, 0, 0, 0, 2, 10],
  ![-2, 0, 0, 1, 0, -4, 0, 0, 0],
  ![-2, 0, 0, 1, 0, 2, 0, 2, 12],
  ![1, 1, -1, 1, 1, 3, 1, 3, 13],
  ![-2, 0, 0, 1, 0, 2, 0, -2, -12],
  ![1, 0, 2, 1, 0, 0, 0, -2, -10]
]

def PU36inv : Matrix (Fin 9) (Fin 9) ℤ := ![
  ![2, 2, 2, 2, -4, -4, 2, -4, 2],
  ![9, -9, -9, 0, 0, 0, 9, 0, 0],
  ![-3, -3, -3, 6, 0, 0, -3, 0, 6],
  ![4, 4, 4, 4, 4, 4, 4, 4, 4],
  ![-9, 9, -9, 0, 18, -9, 9, -9, 0],
  ![0, 0, 0, 0, -6, 3, 0, 3, 0],
  ![-9, -9, 9, -45, 0, 18, 9, -18, 45],
  ![0, 0, 0, 54, 0, -45, 0, 45, -54],
  ![0, 0, 0, -9, 0, 9, 0, -9, 9]
]

def WU1 : Matrix (Fin 9) (Fin 9) ℤ := ![
  ![3, 1, 0, 1, 1, 0, 0, 2, 1],
  ![1, 3, 1, 2, 0, 1, 0, 1, 0],
  ![0, 1, 3, 1, 1, 1, 1, 0, 1],
  ![1, 2, 1, 3, 1, 1, 0, 0, 0],
  ![1, 0, 1, 1, 3, 1, 1, 0, 1],
  ![0, 1, 1, 1, 1, 3, 2, 0, 0],
  ![0, 0, 1, 0, 1, 2, 3, 1, 1],
  ![2, 1, 0, 0, 0, 0, 1, 3, 2],
  ![1, 0, 1, 0, 1, 0, 1, 2, 3]
]

def WU2 : Matrix (Fin 9) (Fin 9) ℤ := ![
  ![17, 10, 4, 9, 8, 3, 4, 15, 11],
  ![10, 17, 9, 15, 5, 9, 4, 8, 4],
  ![4, 9, 15, 10, 10, 11, 10, 4, 8],
  ![9, 15, 10, 17, 9, 10, 4, 4, 3],
  ![8, 5, 10, 9, 15, 10, 10, 5, 9],
  ![3, 9, 11, 10, 10, 17, 14, 3, 4],
  ![4, 4, 10, 4, 10, 14, 17, 8, 10],
  ![15, 8, 4, 4, 5, 3, 8, 19, 15],
  ![11, 4, 8, 3, 9, 4, 10, 15, 17]
]

def AS : Matrix (Fin 9) (Fin 9) ℤ := ![
  ![0, 0, 0, 1, 1, 1, 0, 0, 0],
  ![1, 0, 1, 0, 0, 0, 1, 0, 0],
  ![1, 0, 0, 0, 1, 0, 0, 0, 1],
  ![0, 1, 1, 0, 0, 0, 0, 0, 1],
  ![0, 0, 0, 1, 0, 0, 1, 1, 0],
  ![0, 1, 0, 0, 0, 0, 1, 1, 0],
  ![0, 0, 1, 0, 0, 1, 0, 1, 0],
  ![0, 1, 0, 0, 1, 0, 0, 0, 1],
  ![1, 0, 0, 1, 0, 1, 0, 0, 0]
]

def ASNat : Fin 9 → Fin 9 → ℕ := ![
  ![0, 0, 0, 1, 1, 1, 0, 0, 0],
  ![1, 0, 1, 0, 0, 0, 1, 0, 0],
  ![1, 0, 0, 0, 1, 0, 0, 0, 1],
  ![0, 1, 1, 0, 0, 0, 0, 0, 1],
  ![0, 0, 0, 1, 0, 0, 1, 1, 0],
  ![0, 1, 0, 0, 0, 0, 1, 1, 0],
  ![0, 0, 1, 0, 0, 1, 0, 1, 0],
  ![0, 1, 0, 0, 1, 0, 0, 0, 1],
  ![1, 0, 0, 1, 0, 1, 0, 0, 0]
]

def LS : Matrix (Fin 9) (Fin 9) ℤ := ![
  ![1, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 1, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 1, 0, 0, 0, 0, 0, 0],
  ![0, -1, 1, 1, 0, 0, 0, 0, 0],
  ![1, 0, 0, 0, -1, 0, 0, 0, 0],
  ![1, 1, -1, -1, -1, 1, 0, 0, 0],
  ![-1, -1, 1, 0, 1, 0, 1, 0, 0],
  ![-1, 0, 0, -1, 1, 0, 1, 1, 0],
  ![-2, 1, -2, -2, 1, -2, 1, 4, 1]
]

def LSinv : Matrix (Fin 9) (Fin 9) ℤ := ![
  ![1, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 1, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 1, 0, 0, 0, 0, 0, 0],
  ![0, 1, -1, 1, 0, 0, 0, 0, 0],
  ![1, 0, 0, 0, -1, 0, 0, 0, 0],
  ![0, 0, 0, 1, -1, 1, 0, 0, 0],
  ![0, 1, -1, 0, 1, 0, 1, 0, 0],
  ![0, 0, 0, 1, 0, 0, -1, 1, 0],
  ![1, 0, 1, 0, -2, 2, 3, -4, 1]
]

def RS : Matrix (Fin 9) (Fin 9) ℤ := ![
  ![0, 0, 1, 0, -1, 1, 1, -2, 1],
  ![0, 0, 0, 1, -1, 1, 0, -1, 1],
  ![0, 1, -1, 0, 1, -1, -1, 1, 1],
  ![1, 0, 0, 0, -1, 0, 0, -1, 1],
  ![0, 0, 0, 0, 1, -1, -2, 2, 1],
  ![0, 0, 0, 0, 0, 1, 2, -1, -2],
  ![0, 0, 0, 0, 0, 0, 0, 1, -2],
  ![0, 0, 0, 0, 0, 0, 0, 0, 1],
  ![0, 0, 0, 0, 0, 0, 1, 0, -2]
]

def RSinv : Matrix (Fin 9) (Fin 9) ℤ := ![
  ![0, 0, 0, 1, 1, 1, 0, 0, 0],
  ![1, 0, 1, 0, 0, 0, 1, 0, 0],
  ![1, 0, 0, 0, 1, 0, 0, 0, 1],
  ![0, 1, 0, 0, 1, 0, -1, 0, 2],
  ![0, 0, 0, 0, 1, 1, -1, -1, 0],
  ![0, 0, 0, 0, 0, 1, 1, 0, -2],
  ![0, 0, 0, 0, 0, 0, 0, 2, 1],
  ![0, 0, 0, 0, 0, 0, 1, 2, 0],
  ![0, 0, 0, 0, 0, 0, 0, 1, 0]
]

def PS : Matrix (Fin 9) (Fin 9) ℤ := ![
  ![-2, 0, -2, 1, 1, 1, -1, -3, -13],
  ![1, 0, 4, 1, 1, 1, 0, 1, 5],
  ![-2, -1, 1, 1, -1, -2, 0, -1, -6],
  ![-2, 1, 1, 1, -1, -2, 0, 1, 6],
  ![1, 0, -2, 1, -1, 1, 0, 1, 5],
  ![-2, 0, -2, 1, 1, 1, 1, 3, 13],
  ![1, -1, 1, 1, 0, 1, 0, 0, 1],
  ![4, 0, -2, 1, 0, -2, 0, 0, 0],
  ![1, 1, 1, 1, 0, 1, 0, -2, -11]
]

def PS36inv : Matrix (Fin 9) (Fin 9) ℤ := ![
  ![-2, 1, -2, -2, 1, -2, 1, 4, 1],
  ![0, 0, -9, 9, 0, 0, -9, 0, 9],
  ![-2, 4, 1, 1, -2, -2, 1, -2, 1],
  ![4, 4, 4, 4, 4, 4, 4, 4, 4],
  ![6, 6, -3, -3, -12, 6, -3, 6, -3],
  ![0, 0, -3, -3, 6, 0, 3, -6, 3],
  ![-18, -45, -18, 18, -45, 18, 63, 0, 27],
  ![0, 54, 45, -45, 54, 0, -99, 0, -9],
  ![0, -9, -9, 9, -9, 0, 18, 0, 0]
]

def WS1 : Matrix (Fin 9) (Fin 9) ℤ := ![
  ![3, 0, 1, 1, 1, 1, 1, 0, 1],
  ![0, 3, 1, 0, 1, 0, 1, 1, 2],
  ![1, 1, 3, 0, 0, 1, 1, 1, 1],
  ![1, 0, 0, 3, 1, 2, 1, 1, 0],
  ![1, 1, 0, 1, 3, 1, 0, 0, 2],
  ![1, 0, 1, 2, 1, 3, 0, 1, 0],
  ![1, 1, 1, 1, 0, 0, 3, 2, 0],
  ![0, 1, 1, 1, 0, 1, 2, 3, 0],
  ![1, 2, 1, 0, 2, 0, 0, 0, 3]
]

def WS2 : Matrix (Fin 9) (Fin 9) ℤ := ![
  ![15, 5, 9, 10, 10, 10, 8, 5, 9],
  ![5, 17, 10, 3, 10, 3, 9, 9, 15],
  ![9, 10, 15, 5, 5, 8, 10, 10, 9],
  ![10, 3, 5, 17, 9, 15, 9, 10, 3],
  ![10, 10, 5, 9, 17, 9, 3, 3, 15],
  ![10, 3, 8, 15, 9, 17, 6, 9, 4],
  ![8, 9, 10, 9, 3, 6, 17, 15, 4],
  ![5, 9, 10, 10, 3, 9, 15, 17, 3],
  ![9, 15, 9, 3, 15, 4, 4, 3, 19]
]

def JPST : Matrix (Fin 9) (Fin 9) ℤ := ![
  ![0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 1, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 3, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 9, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, -3, 0, 0, 0],
  ![0, 0, 0, 0, 1, 6, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 8],
  ![0, 0, 0, 0, 0, 0, 1, 0, -17],
  ![0, 0, 0, 0, 0, 0, 0, 1, 8]
]

def smithDiag8 : Matrix (Fin 9) (Fin 9) ℤ :=
  Matrix.diagonal ![1, 1, 1, 1, 1, 1, 1, 1, 0]

/-- Gram matrix `B = A * Aᵀ`. -/
def gramM (A : Matrix (Fin 9) (Fin 9) ℤ) : Matrix (Fin 9) (Fin 9) ℤ :=
  A * Aᵀ

/-- Strict cubic row and column sums (`3` variables per clause, `3` clauses per variable). -/
theorem S1_cubic_regular :
    (∀ i : Fin 9, ∑ j : Fin 9, AU i j = 3) ∧
    (∀ j : Fin 9, ∑ i : Fin 9, AU i j = 3) ∧
    (∀ i : Fin 9, ∑ j : Fin 9, AS i j = 3) ∧
    (∀ j : Fin 9, ∑ i : Fin 9, AS i j = 3) := by
  decide

/-- Variable-adjacency walk connectivity (`(Aᵀ * A)^4` has strictly positive entries everywhere,
    factored through single-step products `W1 = Aᵀ * A` and `W2 = W1 * W1`). -/
theorem S1_variable_connected :
    AUᵀ * AU = WU1 ∧ WU1 * WU1 = WU2 ∧ (∀ i j : Fin 9, 0 < (WU2 * WU2) i j) ∧
    ASᵀ * AS = WS1 ∧ WS1 * WS1 = WS2 ∧ (∀ i j : Fin 9, 0 < (WS2 * WS2) i j) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- Helper lemma: two-sided scaled integer similarity `P * Pinv = Pinv * P = d • 1` (`d ≠ 0`)
    and `B₁ * P₁ = P₁ * J`, `B₂ * P₂ = P₂ * J` implies identical characteristic polynomials AND
    identical Gram power traces `∀ k : ℕ, trace(B₁ ^ k) = trace(B₂ ^ k)`. -/
lemma spectrum_eq_of_int_conj_common {n : Type*} [Fintype n] [DecidableEq n]
    (B₁ B₂ J P₁ P₁inv P₂ P₂inv : Matrix n n ℤ) (d₁ d₂ : ℤ)
    (hd₁ : (d₁ : ℚ) ≠ 0) (hd₂ : (d₂ : ℚ) ≠ 0)
    (hinv₁ : P₁ * P₁inv = d₁ • (1 : Matrix n n ℤ))
    (hinv₁' : P₁inv * P₁ = d₁ • (1 : Matrix n n ℤ))
    (hconj₁ : B₁ * P₁ = P₁ * J)
    (hinv₂ : P₂ * P₂inv = d₂ • (1 : Matrix n n ℤ))
    (hinv₂' : P₂inv * P₂ = d₂ • (1 : Matrix n n ℤ))
    (hconj₂ : B₂ * P₂ = P₂ * J) :
    B₁.charpoly = B₂.charpoly ∧ ∀ k : ℕ, Matrix.trace (B₁ ^ k) = Matrix.trace (B₂ ^ k) := by
  let f := Int.castRingHom ℚ
  let B₁Q := B₁.map f
  let B₂Q := B₂.map f
  let JQ := J.map f
  let P₁Q := P₁.map f
  let Q₁Q := (d₁ : ℚ)⁻¹ • (P₁inv.map f)
  let P₂Q := P₂.map f
  let Q₂Q := (d₂ : ℚ)⁻¹ • (P₂inv.map f)
  have hscale : ∀ (d : ℤ), (d : ℚ) ≠ 0 →
      (d : ℚ)⁻¹ • (d • (1 : Matrix n n ℤ)).map f = (1 : Matrix n n ℚ) := by
    intro d hd
    ext i j
    simp only [Matrix.smul_apply, Matrix.map_apply, Matrix.one_apply, smul_eq_mul, f, eq_intCast]
    split_ifs <;> simp [hd]
  have hP₁Q : P₁Q * Q₁Q = 1 := by
    dsimp [P₁Q, Q₁Q]
    rw [Matrix.mul_smul, ← Matrix.map_mul, hinv₁]
    exact hscale d₁ hd₁
  have hQ₁P₁ : Q₁Q * P₁Q = 1 := by
    dsimp [P₁Q, Q₁Q]
    rw [Matrix.smul_mul, ← Matrix.map_mul, hinv₁']
    exact hscale d₁ hd₁
  have hB₁_eq : P₁Q * JQ * Q₁Q = B₁Q := by
    have hc : B₁Q * P₁Q = P₁Q * JQ := by
      dsimp [B₁Q, P₁Q, JQ]
      rw [← Matrix.map_mul, ← Matrix.map_mul, hconj₁]
    rw [← hc, Matrix.mul_assoc, hP₁Q, Matrix.mul_one]
  have hP₂Q : P₂Q * Q₂Q = 1 := by
    dsimp [P₂Q, Q₂Q]
    rw [Matrix.mul_smul, ← Matrix.map_mul, hinv₂]
    exact hscale d₂ hd₂
  have hQ₂P₂ : Q₂Q * P₂Q = 1 := by
    dsimp [P₂Q, Q₂Q]
    rw [Matrix.smul_mul, ← Matrix.map_mul, hinv₂']
    exact hscale d₂ hd₂
  have hB₂_eq : P₂Q * JQ * Q₂Q = B₂Q := by
    have hc : B₂Q * P₂Q = P₂Q * JQ := by
      dsimp [B₂Q, P₂Q, JQ]
      rw [← Matrix.map_mul, ← Matrix.map_mul, hconj₂]
    rw [← hc, Matrix.mul_assoc, hP₂Q, Matrix.mul_one]
  have hpow : ∀ (B P Q : Matrix n n ℚ), P * Q = 1 → Q * P = 1 → P * JQ * Q = B →
      ∀ k : ℕ, P * (JQ ^ k) * Q = B ^ k := by
    intro B P Q hPQ hQP hB k
    induction k with
    | zero => simp [hPQ]
    | succ k ih =>
      rw [pow_succ, pow_succ, ← ih, ← hB]
      calc P * (JQ ^ k * JQ) * Q = P * JQ ^ k * (Q * P) * JQ * Q := by simp [Matrix.mul_assoc, hQP]
        _ = (P * JQ ^ k * Q) * (P * JQ * Q) := by simp [Matrix.mul_assoc]
  constructor
  · have hmap : Function.Injective (Polynomial.map f) :=
      Polynomial.map_injective f Int.cast_injective
    apply hmap
    rw [← Matrix.charpoly_map, ← Matrix.charpoly_map]
    have hsim₁ : B₁Q.charpoly = JQ.charpoly := by
      rw [← hB₁_eq, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hQ₁P₁, Matrix.one_mul]
    have hsim₂ : B₂Q.charpoly = JQ.charpoly := by
      rw [← hB₂_eq, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hQ₂P₂, Matrix.one_mul]
    exact hsim₁.trans hsim₂.symm
  · intro k
    apply Int.cast_injective (α := ℚ)
    have htr1 : ((Matrix.trace (B₁ ^ k) : ℤ) : ℚ) = Matrix.trace (B₁Q ^ k) := by
      dsimp [B₁Q, Matrix.trace, Matrix.diag]
      rw [← Matrix.map_pow]
      simp [f]
    have htr2 : ((Matrix.trace (B₂ ^ k) : ℤ) : ℚ) = Matrix.trace (B₂Q ^ k) := by
      dsimp [B₂Q, Matrix.trace, Matrix.diag]
      rw [← Matrix.map_pow]
      simp [f]
    rw [htr1, htr2]
    have ht1 : Matrix.trace (B₁Q ^ k) = Matrix.trace (JQ ^ k) := by
      rw [← hpow B₁Q P₁Q Q₁Q hP₁Q hQ₁P₁ hB₁_eq k, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hQ₁P₁, Matrix.one_mul]
    have ht2 : Matrix.trace (B₂Q ^ k) = Matrix.trace (JQ ^ k) := by
      rw [← hpow B₂Q P₂Q Q₂Q hP₂Q hQ₂P₂ hB₂_eq k, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hQ₂P₂, Matrix.one_mul]
    exact ht1.trans ht2.symm

/-- Exact Gram rational-canonical similarity (`BU * PU = PU * JPST`, `BS * PS = PS * JPST`,
    `PU * PU36inv = 36 I`, `PS * PS36inv = 36 I`), identical Gram characteristic polynomials,
    and identical Gram power traces `∀ k : ℕ, tr((AU*AUᵀ)^k) = tr((AS*ASᵀ)^k)`. -/
theorem S1_gram_traces_and_poly :
    PU * PU36inv = (36 : ℤ) • (1 : Matrix (Fin 9) (Fin 9) ℤ) ∧
    PS * PS36inv = (36 : ℤ) • (1 : Matrix (Fin 9) (Fin 9) ℤ) ∧
    gramM AU * PU = PU * JPST ∧
    gramM AS * PS = PS * JPST ∧
    (gramM AU).charpoly = (gramM AS).charpoly ∧
    ∀ k : ℕ, Matrix.trace ((gramM AU) ^ k) = Matrix.trace ((gramM AS) ^ k) := by
  have h1 : PU * PU36inv = (36 : ℤ) • (1 : Matrix (Fin 9) (Fin 9) ℤ) := by decide
  have h1' : PU36inv * PU = (36 : ℤ) • (1 : Matrix (Fin 9) (Fin 9) ℤ) := by decide
  have h2 : PS * PS36inv = (36 : ℤ) • (1 : Matrix (Fin 9) (Fin 9) ℤ) := by decide
  have h2' : PS36inv * PS = (36 : ℤ) • (1 : Matrix (Fin 9) (Fin 9) ℤ) := by decide
  have h3 : gramM AU * PU = PU * JPST := by decide
  have h4 : gramM AS * PS = PS * JPST := by decide
  have hspec := spectrum_eq_of_int_conj_common (gramM AU) (gramM AS) JPST PU PU36inv PS PS36inv
    36 36 (by norm_num) (by norm_num) h1 h1' h3 h2 h2' h4
  exact ⟨h1, h2, h3, h4, hspec.1, hspec.2⟩

/-- Certified integer unimodular Smith normal form `L_i * A_i * R_i = diag(1,1,1,1,1,1,1,1,0)`
    with explicit two-sided integer inverses `L_i * L_i⁻¹ = I` and `R_i * R_i⁻¹ = I`. -/
theorem S1_smith_unimodular_U :
    LU * LUinv = 1 ∧ LUinv * LU = 1 ∧
    RU * RUinv = 1 ∧ RUinv * RU = 1 ∧
    LU * AU * RU = smithDiag8 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide⟩

theorem S1_smith_unimodular_S :
    LS * LSinv = 1 ∧ LSinv * LS = 1 ∧
    RS * RSinv = 1 ∧ RSinv * RS = 1 ∧
    LS * AS * RS = smithDiag8 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide⟩

/-- Explicit unimodular bridge `(LSinv * LU) * AU * (RU * RSinv) = AS` over `ℤ`. -/
theorem S1_unimodular_bridge_U_to_S :
    (LSinv * LU) * AU * (RU * RSinv) = AS ∧
    (LSinv * LU) * (LUinv * LS) = 1 ∧
    (RU * RSinv) * (RS * RUinv) = 1 := by
  refine ⟨by decide, by decide, by decide⟩

/-- Exact-one predicate for a Boolean assignment `x : Fin n → Bool` against `A : Fin m → Fin n → ℕ`. -/
def isExactOneModel {m n : ℕ} (A : Fin m → Fin n → ℕ) (x : Fin n → Bool) : Bool :=
  (List.finRange m).all fun r =>
    ((List.finRange n).foldl (fun acc c => acc + A r c * (x c).toNat) 0) == 1

/-- Exact Boolean model count `N(A) = |{x ∈ {0,1}^n : A x = 1}|`. -/
def exactOneCount (m n : ℕ) (A : Fin m → Fin n → ℕ) : ℕ :=
  (Finset.univ.filter (fun x : Fin n → Bool => isExactOneModel A x = true)).card

/-- Non-dependent `Bool` cons on `Fin (n + 1) → Bool`. -/
def finConsBool {n : ℕ} (b : Bool) (y : Fin n → Bool) : Fin (n + 1) → Bool :=
  Fin.cases b y

lemma finConsBool_zero {n : ℕ} (b : Bool) (y : Fin n → Bool) :
    finConsBool b y 0 = b := rfl

lemma finConsBool_succ {n : ℕ} (b : Bool) (y : Fin n → Bool) (i : Fin n) :
    finConsBool b y i.succ = y i := rfl

lemma finConsBool_injective {n : ℕ} (b : Bool) : Function.Injective (@finConsBool n b) := by
  intro a c h
  funext i
  exact congr_fun h i.succ

lemma finConsBool_tail {n : ℕ} (x : Fin (n + 1) → Bool) :
    finConsBool (x 0) (Fin.tail x) = x := by
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ j => rfl

/-- Fast binary-tree evaluator proven equal to `(Finset.univ.filter P).card`. -/
def countBoolPred : (n : ℕ) → ((Fin n → Bool) → Bool) → ℕ
  | 0, P => if P (Fin.elim0) then 1 else 0
  | n + 1, P =>
      countBoolPred n (fun y => P (finConsBool false y)) +
      countBoolPred n (fun y => P (finConsBool true y))

lemma countBoolPred_eq_card : ∀ (n : ℕ) (P : (Fin n → Bool) → Bool),
    countBoolPred n P = (Finset.univ.filter (fun x => P x = true)).card
  | 0, P => by
    simp only [countBoolPred]
    have huniv : (Finset.univ : Finset (Fin 0 → Bool)) = {Fin.elim0} := by
      ext x
      simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      funext i
      exact Fin.elim0 i
    rw [huniv, Finset.filter_singleton]
    by_cases h : P Fin.elim0 = true <;> simp [h]
  | n + 1, P => by
    simp only [countBoolPred, countBoolPred_eq_card n]
    let S := Finset.univ.filter (fun x : Fin (n + 1) → Bool => P x = true)
    let S0 := Finset.univ.filter (fun y : Fin n → Bool => P (finConsBool false y) = true)
    let S1 := Finset.univ.filter (fun y : Fin n → Bool => P (finConsBool true y) = true)
    change S0.card + S1.card = S.card
    let e0 : (Fin n → Bool) ↪ (Fin (n + 1) → Bool) := ⟨finConsBool false, finConsBool_injective false⟩
    let e1 : (Fin n → Bool) ↪ (Fin (n + 1) → Bool) := ⟨finConsBool true, finConsBool_injective true⟩
    have hsplit : S = S0.map e0 ∪ S1.map e1 := by
      ext x
      simp only [S, S0, S1, e0, e1, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_union, Finset.mem_map, Function.Embedding.coeFn_mk]
      constructor
      · intro hx
        have hct := finConsBool_tail x
        cases hx0 : x 0
        · left
          rw [hx0] at hct
          refine ⟨Fin.tail x, ?_, hct⟩
          rwa [hct]
        · right
          rw [hx0] at hct
          refine ⟨Fin.tail x, ?_, hct⟩
          rwa [hct]
      · rintro (⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩) <;> exact hy
    have hdisj : Disjoint (S0.map e0) (S1.map e1) := by
      rw [Finset.disjoint_left]
      rintro x hx0 hx1
      simp only [e0, e1, Finset.mem_map, Function.Embedding.coeFn_mk] at hx0 hx1
      obtain ⟨y0, _, rfl⟩ := hx0
      obtain ⟨y1, _, heq⟩ := hx1
      have h0 := congr_fun heq 0
      rw [finConsBool_zero, finConsBool_zero] at h0
      exact Bool.noConfusion h0
    rw [hsplit, Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map]

lemma exactOneCount_eq_tree (m n : ℕ) (A : Fin m → Fin n → ℕ) :
    exactOneCount m n A = countBoolPred n (isExactOneModel A) :=
  (countBoolPred_eq_card n (isExactOneModel A)).symm

/-- Unique Boolean witness `(0, 0, 0, 0, 0, 1, 1, 0, 1)` of `PST-009-S`. -/
def witnessAS : Fin 9 → Bool :=
  ![false, false, false, false, false, true, true, false, true]

/-- Six-clause contradiction submatrix `{2, 3, 4, 6, 7, 8}` (zero-based `{1, 2, 3, 5, 6, 7}`) of `AU`. -/
def AUCore6 : Fin 6 → Fin 9 → ℕ :=
  fun r c => AUNat (![1, 2, 3, 5, 6, 7] r) c

/-- Theorem S2(a): `N(AU) = 0`, its 6-clause core already has count `0`, and `N(AS) = 1` with `witnessAS`. -/
theorem S2_opposite_boolean_counts :
    exactOneCount 9 9 AUNat = 0 ∧
    exactOneCount 6 9 AUCore6 = 0 ∧
    exactOneCount 9 9 ASNat = 1 ∧
    isExactOneModel ASNat witnessAS = true := by
  rw [exactOneCount_eq_tree, exactOneCount_eq_tree, exactOneCount_eq_tree]
  refine ⟨by decide, by decide, by decide, by decide⟩

/-- Theorem S2(b) (Poole's representation insufficiency in general fiber form). -/
theorem S2_summary_insufficiency {α β γ : Type*} (I : α → β) (O : α → γ)
    (x₁ x₂ : α) (hcoll : I x₁ = I x₂) (hsep : O x₁ ≠ O x₂) :
    ¬ ∃ g : β → γ, ∀ x, O x = g (I x) := by
  rintro ⟨g, hg⟩
  apply hsep
  rw [hg x₁, hg x₂, hcoll]

/-- Concrete instantiation on `{AU, AS}` for any invariant summary `I` equal on `AU` and `AS`. -/
theorem S2_pst_spectral_smith_insufficiency {β : Type*} (I : (Fin 9 → Fin 9 → ℕ) → β)
    (hI : I AUNat = I ASNat) :
    ¬ ∃ g : β → ℕ, ∀ A, exactOneCount 9 9 A = g (I A) := by
  apply S2_summary_insufficiency I (exactOneCount 9 9) AUNat ASNat hI
  have hcounts := S2_opposite_boolean_counts
  omega

end SpectralTwins
