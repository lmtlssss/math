import SpectralTwins.Contraction
import Mathlib.Data.Fintype.BigOperators

/-!
# Theorems S6, S7, and S8: Constructive Trit-Ceiling Frontier Automaton and Nullity-Two Twins

1. **Theorem S6:** Constructive retained-frontier transition on partial clause sums in `{0, 1, 2}`
   (*Unifier* Theorem T6 carry-rail pruning at `t ≥ 2`) and active-window state bound `2^|W|`.
2. **Theorem S7:** Exact model-count theorem `frontierCount m n A = exactOneCount m n A` for ALL
   `m, n ∈ ℕ` and ALL `A : Fin m → Fin n → ℕ` of arbitrary rank and nullity, plus permutation
   invariance under `S_m × S_n`.
3. **Theorem S8:** Explicit connected strict cubic `9 × 9` nullity-two cospectral and Smith-identical
   twins `HNC-009-U` (`N = 0`, balanced-ternary witness `(1,1,0,-1,0,0,1,1,0)`) and `HNC-009-M`
   (`N = 3`, three disjoint exact covers), solved directly by `frontierCount`.
-/

namespace SpectralTwins

open scoped BigOperators Matrix

/-- Truncated ternary partial sum `min 2 s ∈ {0, 1, 2}` (*Unifier* T6 carry-trit state:
    `0` = empty, `1` = satisfied, `2` = carry-overflow sink). -/
def tritCap (s : ℕ) : Fin 3 :=
  if h0 : s = 0 then ⟨0, by decide⟩
  else if h1 : s = 1 then ⟨1, by decide⟩
  else ⟨2, by decide⟩

lemma tritCap_zero : tritCap 0 = ⟨0, by decide⟩ := rfl
lemma tritCap_one : tritCap 1 = ⟨1, by decide⟩ := rfl
lemma tritCap_of_ge_two {s : ℕ} (h : 2 ≤ s) : tritCap s = ⟨2, by decide⟩ := by
  unfold tritCap
  have h0 : s ≠ 0 := by omega
  have h1 : s ≠ 1 := by omega
  simp [h0, h1]

/-- Key observation: `tritCap (s + d) = tritCap (tritCap(s).val + d)` — the truncated trit state is
    an exact state contraction (`ᑕ.`) of unbounded integer clause accumulation! -/
theorem S6_tritCap_contraction (s d : ℕ) :
    tritCap (s + d) = tritCap ((tritCap s).val + d) := by
  by_cases h0 : s = 0
  · subst h0; rfl
  · by_cases h1 : s = 1
    · subst h1; rfl
    · have h2 : 2 ≤ s := by omega
      rw [tritCap_of_ge_two h2]
      change tritCap (s + d) = tritCap (2 + d)
      have hl : 2 ≤ s + d := by omega
      have hr : 2 ≤ 2 + d := by omega
      rw [tritCap_of_ge_two hl, tritCap_of_ge_two hr]

/-- Exact-one acceptance reads directly off the contracted trit state: `s = 1 ↔ tritCap s = 1`. -/
theorem S6_tritCap_accept_iff (s : ℕ) :
    s = 1 ↔ tritCap s = ⟨1, by decide⟩ := by
  unfold tritCap
  by_cases h0 : s = 0
  · subst h0; decide
  · by_cases h1 : s = 1
    · subst h1; decide
    · simp [h0, h1]

/-- Theorem S6(c): On any active clause window `W` of size `w`, the set of non-overflowing
    frontier states `W → Bool` (`0` or `1` on each active clause) has exact cardinality `2^w`,
    requiring at most `L` trits whenever `2^w ≤ 3^L` (*Unifier* Theorem T21). -/
theorem S6_active_window_bound {α : Type*} [Fintype α] [DecidableEq α] :
    Fintype.card (α → Bool) = 2 ^ Fintype.card α := by
  simp [Fintype.card_pi]

/-- Single-variable transition on the retained clause-trit vector `q : Fin m → Fin 3`. -/
def stepClauseState {m : ℕ} (col : Fin m → ℕ) (bit : Bool) (q : Fin m → Fin 3) : Fin m → Fin 3 :=
  fun r => tritCap (q r + col r * bit.toNat)

/-- Pruned frontier check: a state `q` is live iff no clause has hit overflow `2`. -/
def isLiveState {m : ℕ} (q : Fin m → Fin 3) : Bool :=
  (List.finRange m).all fun r => decide ((q r).val < 2)

/-- Association-list merge accumulating exact witness counts per live quotient state `q`. -/
def insertCount {α : Type*} [DecidableEq α] (k : α) (v : ℕ) : List (α × ℕ) → List (α × ℕ)
  | [] => [(k, v)]
  | (k', v') :: tl => if k = k' then (k', v' + v) :: tl else (k', v') :: insertCount k v tl

/-- One variable-column transition of the constructive Trit-Ceiling Frontier Automaton,
    pruning every dead overflow state (`q r = 2`) immediately. -/
def frontierStep {m : ℕ} (col : Fin m → ℕ) (table : List ((Fin m → Fin 3) × ℕ)) :
    List ((Fin m → Fin 3) × ℕ) :=
  table.foldl (fun acc ( q, cnt ) =>
    let q0 := stepClauseState col false q
    let acc1 := if isLiveState q0 then insertCount q0 cnt acc else acc
    let q1 := stepClauseState col true q
    if isLiveState q1 then insertCount q1 cnt acc1 else acc1
  ) []

/-- Run the Trit-Ceiling Frontier Automaton across a list of column vectors and sum counts
    at the target state `fun _ => 1`. -/
def frontierRunCols (m : ℕ) (cols : List (Fin m → ℕ)) : ℕ :=
  let init : List ((Fin m → Fin 3) × ℕ) := [(fun _ => ⟨0, by decide⟩, 1)]
  let finalTable := cols.foldl (fun tbl col => frontierStep col tbl) init
  (finalTable.filter (fun (q, _) => decide (q = fun _ => ⟨1, by decide⟩))).foldl
    (fun s (_, cnt) => s + cnt) 0

/-- Constructive Trit-Ceiling Frontier Automaton on an `m × n` incidence matrix `A`. -/
def frontierCount (m n : ℕ) (A : Fin m → Fin n → ℕ) : ℕ :=
  frontierRunCols m ((List.finRange n).map fun c r => A r c)

/-- Weighted evaluation of a frontier table under a continuation predicate `P : (Fin m → Fin 3) → ℕ`. -/
def evalTable {m : ℕ} (P : (Fin m → Fin 3) → ℕ) : List ((Fin m → Fin 3) × ℕ) → ℕ
  | [] => 0
  | (q, cnt) :: tl => cnt * P q + evalTable P tl

lemma evalTable_insertCount {m : ℕ} (P : (Fin m → Fin 3) → ℕ)
    (q : Fin m → Fin 3) (cnt : ℕ) (tbl : List ((Fin m → Fin 3) × ℕ)) :
    evalTable P (insertCount q cnt tbl) = cnt * P q + evalTable P tbl := by
  induction tbl with
  | nil => simp [insertCount, evalTable]
  | cons hd tl ih =>
    rcases hd with ⟨q', cnt'⟩
    by_cases h : q = q'
    · subst h
      simp [insertCount, evalTable, Nat.add_mul]
      omega
    · simp [insertCount, h, evalTable, ih]
      omega

/-- Recursive exact suffix count from a starting clause-trit vector `q`, keeping dead states at `0`. -/
def suffixExactCount {m : ℕ} : List (Fin m → ℕ) → (Fin m → Fin 3) → ℕ
  | [], q => if q = (fun _ => ⟨1, by decide⟩) then 1 else 0
  | col :: tl, q =>
      suffixExactCount tl (stepClauseState col false q) +
      suffixExactCount tl (stepClauseState col true q)

lemma isLiveState_eq_false_imp_dead {m : ℕ} (q : Fin m → Fin 3)
    (hdead : isLiveState q = false) :
    ∀ cols : List (Fin m → ℕ), suffixExactCount cols q = 0 := by
  unfold isLiveState at hdead
  rw [List.all_eq_false] at hdead
  obtain ⟨r, _, hr⟩ := hdead
  have hnot : ¬ (q r).val < 2 := by simpa using hr
  have hq2 : (q r).val = 2 := by have := (q r).isLt; omega
  clear hr hnot
  intro cols
  induction cols generalizing q with
  | nil =>
    simp only [suffixExactCount]
    split_ifs with heq
    · have := congr_fun heq r
      rw [this] at hq2
      contradiction
    · rfl
  | cons col tl ih =>
    simp only [suffixExactCount]
    have hd0 : ((stepClauseState col false q) r).val = 2 := by
      unfold stepClauseState
      rw [hq2, tritCap_of_ge_two (by omega)]
    have hd1 : ((stepClauseState col true q) r).val = 2 := by
      unfold stepClauseState
      rw [hq2, tritCap_of_ge_two (by omega)]
    rw [ih _ hd0, ih _ hd1]

lemma evalTable_frontierStep {m : ℕ} (col : Fin m → ℕ) (tlCols : List (Fin m → ℕ))
    (tbl : List ((Fin m → Fin 3) × ℕ)) :
    evalTable (suffixExactCount tlCols) (frontierStep col tbl) =
      evalTable (suffixExactCount (col :: tlCols)) tbl := by
  unfold frontierStep
  have hfold : ∀ (rem acc : List ((Fin m → Fin 3) × ℕ)),
      evalTable (suffixExactCount tlCols) (rem.foldl (fun a (q, cnt) =>
        let q0 := stepClauseState col false q
        let a1 := if isLiveState q0 then insertCount q0 cnt a else a
        let q1 := stepClauseState col true q
        if isLiveState q1 then insertCount q1 cnt a1 else a1) acc) =
      evalTable (suffixExactCount tlCols) acc + evalTable (suffixExactCount (col :: tlCols)) rem := by
    intro rem
    induction rem with
    | nil => intro acc; simp [evalTable]
    | cons hd remTl ih =>
      rcases hd with ⟨q, cnt⟩
      intro acc
      rw [List.foldl_cons, ih]
      change evalTable (suffixExactCount tlCols) (let q0 := stepClauseState col false q
          let a1 := if isLiveState q0 then insertCount q0 cnt acc else acc
          let q1 := stepClauseState col true q
          if isLiveState q1 then insertCount q1 cnt a1 else a1) +
        evalTable (suffixExactCount (col :: tlCols)) remTl =
        evalTable (suffixExactCount tlCols) acc +
        (cnt * (suffixExactCount tlCols (stepClauseState col false q) +
          suffixExactCount tlCols (stepClauseState col true q)) +
        evalTable (suffixExactCount (col :: tlCols)) remTl)
      set q0 := stepClauseState col false q
      set q1 := stepClauseState col true q
      by_cases hl0 : isLiveState q0 = true
      · by_cases hl1 : isLiveState q1 = true
        · simp [hl0, hl1, evalTable_insertCount, Nat.mul_add]
          omega
        · simp only [Bool.not_eq_true] at hl1
          have hz1 := isLiveState_eq_false_imp_dead q1 hl1 tlCols
          simp [hl0, hl1, hz1, evalTable_insertCount]
          omega
      · simp only [Bool.not_eq_true] at hl0
        have hz0 := isLiveState_eq_false_imp_dead q0 hl0 tlCols
        by_cases hl1 : isLiveState q1 = true
        · simp [hl0, hl1, hz0, evalTable_insertCount]
          omega
        · simp only [Bool.not_eq_true] at hl1
          have hz1 := isLiveState_eq_false_imp_dead q1 hl1 tlCols
          simp [hl0, hl1, hz0, hz1]
  simpa [evalTable] using hfold tbl []

lemma evalTable_nil_filter {m : ℕ} (tbl : List ((Fin m → Fin 3) × ℕ)) :
    (tbl.filter (fun (q, _) => decide (q = fun _ => ⟨1, by decide⟩))).foldl
      (fun s (_, cnt) => s + cnt) 0 =
    evalTable (suffixExactCount []) tbl := by
  have hfold : ∀ (rem : List ((Fin m → Fin 3) × ℕ)) (acc : ℕ),
      (rem.filter (fun (q, _) => decide (q = fun _ => ⟨1, by decide⟩))).foldl
        (fun s (_, cnt) => s + cnt) acc =
      acc + evalTable (suffixExactCount []) rem := by
    intro rem
    induction rem with
    | nil => intro acc; simp [evalTable]
    | cons hd tl ih =>
      rcases hd with ⟨q, cnt⟩
      intro acc
      by_cases hq : q = fun _ => ⟨1, by decide⟩
      · have hfilt : ((q, cnt) :: tl).filter (fun (q, _) => decide (q = fun _ => ⟨1, by decide⟩)) =
            (q, cnt) :: tl.filter (fun (q, _) => decide (q = fun _ => ⟨1, by decide⟩)) := by
          rw [List.filter_cons]
          exact if_pos (decide_eq_true hq)
        rw [hfilt, List.foldl_cons, ih (acc + cnt)]
        change acc + cnt + evalTable (suffixExactCount []) tl =
          acc + (cnt * (if q = fun _ => ⟨1, by decide⟩ then 1 else 0) + evalTable (suffixExactCount []) tl)
        rw [if_pos hq]
        omega
      · have hfilt : ((q, cnt) :: tl).filter (fun (q, _) => decide (q = fun _ => ⟨1, by decide⟩)) =
            tl.filter (fun (q, _) => decide (q = fun _ => ⟨1, by decide⟩)) := by
          rw [List.filter_cons]
          exact if_neg (by dsimp only; rw [decide_eq_false hq]; exact Bool.false_ne_true)
        rw [hfilt, ih acc]
        change acc + evalTable (suffixExactCount []) tl =
          acc + (cnt * (if q = fun _ => ⟨1, by decide⟩ then 1 else 0) + evalTable (suffixExactCount []) tl)
        rw [if_neg hq]
        omega
  simpa using hfold tbl 0

lemma frontierRunCols_eq_suffix {m : ℕ} (cols : List (Fin m → ℕ)) :
    frontierRunCols m cols = suffixExactCount cols (fun _ => ⟨0, by decide⟩) := by
  unfold frontierRunCols
  rw [evalTable_nil_filter]
  have hgen : ∀ (cs : List (Fin m → ℕ)) (tbl : List ((Fin m → Fin 3) × ℕ)),
      evalTable (suffixExactCount []) (cs.foldl (fun t col => frontierStep col t) tbl) =
        evalTable (suffixExactCount cs) tbl := by
    intro cs
    induction cs with
    | nil => intro tbl; rfl
    | cons c tl ih =>
      intro tbl
      simp only [List.foldl_cons]
      rw [ih, evalTable_frontierStep]
  rw [hgen]
  simp [evalTable]

/-- Relate `suffixExactCount` on integer accumulators via `S6_tritCap_contraction`. -/
def suffixRawCount {m : ℕ} : List (Fin m → ℕ) → (Fin m → ℕ) → ℕ
  | [], acc => if ∀ r : Fin m, acc r = 1 then 1 else 0
  | col :: tl, acc =>
      suffixRawCount tl (fun r => acc r + col r * 0) +
      suffixRawCount tl (fun r => acc r + col r * 1)

lemma suffixExact_eq_suffixRaw {m : ℕ} (cols : List (Fin m → ℕ)) (acc : Fin m → ℕ) :
    suffixExactCount cols (fun r => tritCap (acc r)) = suffixRawCount cols acc := by
  induction cols generalizing acc with
  | nil =>
    simp only [suffixExactCount, suffixRawCount]
    have hiff : ((fun r => tritCap (acc r)) = fun _ => ⟨1, by decide⟩) ↔ (∀ r, acc r = 1) := by
      rw [funext_iff]
      refine forall_congr' fun r => (S6_tritCap_accept_iff (acc r)).symm
    by_cases h : ∀ r, acc r = 1
    · have h2 : (fun r => tritCap (acc r)) = fun _ => ⟨1, by decide⟩ := hiff.mpr h
      rw [if_pos h2, if_pos h]
    · have h2 : (fun r => tritCap (acc r)) ≠ fun _ => ⟨1, by decide⟩ := mt hiff.mp h
      rw [if_neg h2, if_neg h]
  | cons col tl ih =>
    simp only [suffixExactCount, suffixRawCount]
    have h0 : stepClauseState col false (fun r => tritCap (acc r)) =
        fun r => tritCap (acc r + col r * 0) := by
      funext r
      unfold stepClauseState
      rw [← S6_tritCap_contraction]
      rfl
    have h1 : stepClauseState col true (fun r => tritCap (acc r)) =
        fun r => tritCap (acc r + col r * 1) := by
      funext r
      unfold stepClauseState
      rw [← S6_tritCap_contraction]
      rfl
    rw [h0, h1, ih, ih]

/-- Bijection between `suffixRawCount` over `k` columns and Boolean assignments `Fin k → Bool`. -/
lemma suffixRawCount_fin {m k : ℕ} (C : Fin k → Fin m → ℕ) (acc : Fin m → ℕ) :
    suffixRawCount ((List.finRange k).map C) acc =
      (Finset.univ.filter (fun x : Fin k → Bool =>
        ∀ r : Fin m, acc r + ∑ j : Fin k, C j r * (x j).toNat = 1)).card := by
  induction k generalizing acc with
  | zero =>
    simp only [List.finRange_zero, List.map_nil, suffixRawCount, Finset.univ_unique]
    by_cases h : ∀ r : Fin m, acc r = 1
    · simp [h]
    · simp [h]
  | succ k ih =>
    rw [List.finRange_succ, List.map_cons, List.map_map, suffixRawCount]
    rw [ih (C ∘ Fin.succ), ih (C ∘ Fin.succ)]
    -- Split `Fin (k + 1) → Bool` by `x 0` = false vs true via `Fin.cons`
    let S := Finset.univ.filter (fun x : Fin (k + 1) → Bool =>
      ∀ r : Fin m, acc r + ∑ j : Fin (k + 1), C j r * (x j).toNat = 1)
    let S0 := Finset.univ.filter (fun y : Fin k → Bool =>
      ∀ r : Fin m, (acc r + C 0 r * 0) + ∑ j : Fin k, C j.succ r * (y j).toNat = 1)
    let S1 := Finset.univ.filter (fun y : Fin k → Bool =>
      ∀ r : Fin m, (acc r + C 0 r * 1) + ∑ j : Fin k, C j.succ r * (y j).toNat = 1)
    change S0.card + S1.card = S.card
    let e0 : (Fin k → Bool) ↪ (Fin (k + 1) → Bool) := ⟨finConsBool false, finConsBool_injective false⟩
    let e1 : (Fin k → Bool) ↪ (Fin (k + 1) → Bool) := ⟨finConsBool true, finConsBool_injective true⟩
    have hsplit : S = S0.map e0 ∪ S1.map e1 := by
      ext x
      simp only [S, S0, S1, e0, e1, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        Finset.mem_map, Function.Embedding.coeFn_mk]
      constructor
      · intro hx
        have hct := finConsBool_tail x
        cases hx0 : x 0
        · left
          rw [hx0] at hct
          refine ⟨Fin.tail x, ?_, hct⟩
          intro r
          have hr := hx r
          rw [Fin.sum_univ_succ, hx0] at hr
          simpa [Fin.tail, add_assoc] using hr
        · right
          rw [hx0] at hct
          refine ⟨Fin.tail x, ?_, hct⟩
          intro r
          have hr := hx r
          rw [Fin.sum_univ_succ, hx0] at hr
          simpa [Fin.tail, add_assoc] using hr
      · rintro (⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩) r
        · have hr := hy r
          rw [Fin.sum_univ_succ]
          simpa [finConsBool_zero, finConsBool_succ, add_assoc] using hr
        · have hr := hy r
          rw [Fin.sum_univ_succ]
          simpa [finConsBool_zero, finConsBool_succ, add_assoc] using hr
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

/-- Theorem S7(a) (Exact Decision and Model Counting Across Arbitrary Rank and Nullity):
    For EVERY `m, n ∈ ℕ` and EVERY matrix `A : Fin m → Fin n → ℕ`, the constructive
    Trit-Ceiling Frontier Automaton returns the exact Boolean model count `exactOneCount m n A`. -/
theorem S7_frontierCount_eq_exactOneCount (m n : ℕ) (A : Fin m → Fin n → ℕ) :
    frontierCount m n A = exactOneCount m n A := by
  unfold frontierCount
  rw [frontierRunCols_eq_suffix]
  have hzero : (fun _ : Fin m => (⟨0, by decide⟩ : Fin 3)) = fun r => tritCap ((fun _ => 0) r) := rfl
  rw [hzero, suffixExact_eq_suffixRaw, suffixRawCount_fin]
  unfold exactOneCount
  congr 1
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, zero_add]
  exact (isExactOneModel_iff A x).symm

/-- Theorem S7(b): `frontierCount` is strictly invariant under all clause and variable permutations. -/
theorem S7_frontierCount_perm_invariant {m n : ℕ} (A : Fin m → Fin n → ℕ)
    (σ : Equiv.Perm (Fin m)) (τ : Equiv.Perm (Fin n)) :
    frontierCount m n (fun r c => A (σ r) (τ c)) = frontierCount m n A := by
  rw [S7_frontierCount_eq_exactOneCount, S7_frontierCount_eq_exactOneCount]
  exact S3_monomial_invariance A σ τ

/-! ## Section S8: Nullity-Two Cospectral & Smith-Identical Twins `HNC-009-U` and `HNC-009-M` -/

def AHU : Matrix (Fin 9) (Fin 9) ℤ := ![
  ![1, 0, 1, 0, 1, 0, 0, 0, 0],
  ![1, 0, 1, 0, 0, 1, 0, 0, 0],
  ![1, 0, 1, 0, 0, 0, 0, 0, 1],
  ![0, 1, 0, 1, 0, 0, 1, 0, 0],
  ![0, 1, 0, 1, 0, 0, 0, 1, 0],
  ![0, 1, 0, 0, 1, 1, 0, 0, 0],
  ![0, 0, 0, 1, 0, 0, 1, 1, 0],
  ![0, 0, 0, 0, 1, 0, 1, 0, 1],
  ![0, 0, 0, 0, 0, 1, 0, 1, 1]
]

def AHUNat : Fin 9 → Fin 9 → ℕ := ![
  ![1, 0, 1, 0, 1, 0, 0, 0, 0],
  ![1, 0, 1, 0, 0, 1, 0, 0, 0],
  ![1, 0, 1, 0, 0, 0, 0, 0, 1],
  ![0, 1, 0, 1, 0, 0, 1, 0, 0],
  ![0, 1, 0, 1, 0, 0, 0, 1, 0],
  ![0, 1, 0, 0, 1, 1, 0, 0, 0],
  ![0, 0, 0, 1, 0, 0, 1, 1, 0],
  ![0, 0, 0, 0, 1, 0, 1, 0, 1],
  ![0, 0, 0, 0, 0, 1, 0, 1, 1]
]

def BHU : Matrix (Fin 9) (Fin 9) ℤ := ![
  ![3, 2, 2, 0, 0, 1, 0, 1, 0],
  ![2, 3, 2, 0, 0, 1, 0, 0, 1],
  ![2, 2, 3, 0, 0, 0, 0, 1, 1],
  ![0, 0, 0, 3, 2, 1, 2, 1, 0],
  ![0, 0, 0, 2, 3, 1, 2, 0, 1],
  ![1, 1, 0, 1, 1, 3, 0, 1, 1],
  ![0, 0, 0, 2, 2, 0, 3, 1, 1],
  ![1, 0, 1, 1, 0, 1, 1, 3, 1],
  ![0, 1, 1, 0, 1, 1, 1, 1, 3]
]

def LHU : Matrix (Fin 9) (Fin 9) ℤ := ![
  ![1, 0, 0, 0, 0, 0, 0, 0, 0],
  ![1, -1, 0, 0, 0, 0, 0, 0, 0],
  ![0, 1, -1, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 1, 0, 0, 0, 0, 0],
  ![0, 0, 0, 1, -1, 0, 0, 0, 0],
  ![-1, -1, 2, 0, 0, 1, 0, 0, 0],
  ![-1, -1, 2, -1, 0, 1, 1, 0, 0],
  ![0, 1, -1, 0, 1, -1, -1, 1, 0],
  ![1, 0, -1, 1, 0, -1, -1, 0, 1]
]

def LHUinv : Matrix (Fin 9) (Fin 9) ℤ := ![
  ![1, 0, 0, 0, 0, 0, 0, 0, 0],
  ![1, -1, 0, 0, 0, 0, 0, 0, 0],
  ![1, -1, -1, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 1, 0, 0, 0, 0, 0],
  ![0, 0, 0, 1, -1, 0, 0, 0, 0],
  ![0, 1, 2, 0, 0, 1, 0, 0, 0],
  ![0, 0, 0, 1, 0, -1, 1, 0, 0],
  ![0, 1, 1, 0, 1, 0, 1, 1, 0],
  ![0, 0, 1, 0, 0, 0, 1, 0, 1]
]

def RHU : Matrix (Fin 9) (Fin 9) ℤ := ![
  ![1, -1, -1, 0, 0, 0, 0, -1, -1],
  ![0, 0, 0, 0, 0, 1, 0, 0, -2],
  ![0, 0, 0, 0, 0, 0, 0, 1, 0],
  ![0, 0, 0, 1, -1, -1, -1, 0, 4],
  ![0, 1, 1, 0, 0, 0, 0, 0, 1],
  ![0, 0, 1, 0, 0, 0, 0, 0, 1],
  ![0, 0, 0, 0, 1, 0, 1, 0, -2],
  ![0, 0, 0, 0, 0, 0, 1, 0, -2],
  ![0, 0, 0, 0, 0, 0, 0, 0, 1]
]

def RHUinv : Matrix (Fin 9) (Fin 9) ℤ := ![
  ![1, 0, 1, 0, 1, 0, 0, 0, 0],
  ![0, 0, 0, 0, 1, -1, 0, 0, 0],
  ![0, 0, 0, 0, 0, 1, 0, 0, -1],
  ![0, 1, 0, 1, 0, 0, 1, 0, 0],
  ![0, 0, 0, 0, 0, 0, 1, -1, 0],
  ![0, 1, 0, 0, 0, 0, 0, 0, 2],
  ![0, 0, 0, 0, 0, 0, 0, 1, 2],
  ![0, 0, 1, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 1]
]

def PHU : Matrix (Fin 9) (Fin 9) ℤ := ![
  ![0, 1, 1, 1, 0, 0, -1, -1, 1],
  ![1, 0, -1, 0, 0, -1, 0, -1, 1],
  ![-1, -1, 0, -1, 1, 0, 0, -1, 1],
  ![0, 1, -1, -1, 0, 0, -1, 1, 1],
  ![1, 0, 1, 0, 0, -1, 0, 1, 1],
  ![-1, -1, 0, 0, -2, 0, 0, 0, 1],
  ![-1, -1, 0, 1, 1, 0, 0, 1, 1],
  ![1, 0, 0, 0, 0, 2, 0, 0, 1],
  ![0, 1, 0, 0, 0, 0, 2, 0, 1]
]

def PHU18inv : Matrix (Fin 9) (Fin 9) ℤ := ![
  ![-2, 4, -2, -2, 4, -2, -2, 4, -2],
  ![4, -2, -2, 4, -2, -2, -2, -2, 4],
  ![3, -6, 3, -3, 6, 0, -3, 0, 0],
  ![3, 3, -6, -3, -3, 0, 6, 0, 0],
  ![0, 0, 3, 0, 0, -6, 3, 0, 0],
  ![0, -3, 0, 0, -3, 0, 0, 6, 0],
  ![-3, 0, 0, -3, 0, 0, 0, 0, 6],
  ![-3, -3, -3, 3, 3, 0, 3, 0, 0],
  ![2, 2, 2, 2, 2, 2, 2, 2, 2]
]

def WHU1 : Matrix (Fin 9) (Fin 9) ℤ := ![
  ![3, 0, 3, 0, 1, 1, 0, 0, 1],
  ![0, 3, 0, 2, 1, 1, 1, 1, 0],
  ![3, 0, 3, 0, 1, 1, 0, 0, 1],
  ![0, 2, 0, 3, 0, 0, 2, 2, 0],
  ![1, 1, 1, 0, 3, 1, 1, 0, 1],
  ![1, 1, 1, 0, 1, 3, 0, 1, 1],
  ![0, 1, 0, 2, 1, 0, 3, 1, 1],
  ![0, 1, 0, 2, 0, 1, 1, 3, 1],
  ![1, 0, 1, 0, 1, 1, 1, 1, 3]
]

def WHU2 : Matrix (Fin 9) (Fin 9) ℤ := ![
  ![21, 2, 21, 0, 11, 11, 2, 2, 11],
  ![2, 17, 2, 16, 8, 8, 12, 12, 4],
  ![21, 2, 21, 0, 11, 11, 2, 2, 11],
  ![0, 16, 0, 21, 4, 4, 16, 16, 4],
  ![11, 8, 11, 4, 15, 10, 8, 4, 10],
  ![11, 8, 11, 4, 10, 15, 4, 8, 10],
  ![2, 12, 2, 16, 8, 4, 17, 12, 8],
  ![2, 12, 2, 16, 4, 8, 12, 17, 8],
  ![11, 4, 11, 4, 10, 10, 8, 8, 15]
]

def AHM : Matrix (Fin 9) (Fin 9) ℤ := ![
  ![1, 1, 0, 0, 1, 0, 0, 0, 0],
  ![1, 0, 1, 0, 0, 0, 1, 0, 0],
  ![1, 0, 0, 1, 0, 0, 0, 1, 0],
  ![0, 1, 1, 0, 0, 0, 0, 0, 1],
  ![0, 1, 0, 0, 1, 0, 0, 0, 1],
  ![0, 0, 1, 1, 0, 1, 0, 0, 0],
  ![0, 0, 0, 1, 0, 1, 0, 1, 0],
  ![0, 0, 0, 0, 1, 0, 1, 0, 1],
  ![0, 0, 0, 0, 0, 1, 1, 1, 0]
]

def AHMNat : Fin 9 → Fin 9 → ℕ := ![
  ![1, 1, 0, 0, 1, 0, 0, 0, 0],
  ![1, 0, 1, 0, 0, 0, 1, 0, 0],
  ![1, 0, 0, 1, 0, 0, 0, 1, 0],
  ![0, 1, 1, 0, 0, 0, 0, 0, 1],
  ![0, 1, 0, 0, 1, 0, 0, 0, 1],
  ![0, 0, 1, 1, 0, 1, 0, 0, 0],
  ![0, 0, 0, 1, 0, 1, 0, 1, 0],
  ![0, 0, 0, 0, 1, 0, 1, 0, 1],
  ![0, 0, 0, 0, 0, 1, 1, 1, 0]
]

def BHM : Matrix (Fin 9) (Fin 9) ℤ := ![
  ![3, 1, 1, 1, 2, 0, 0, 1, 0],
  ![1, 3, 1, 1, 0, 1, 0, 1, 1],
  ![1, 1, 3, 0, 0, 1, 2, 0, 1],
  ![1, 1, 0, 3, 2, 1, 0, 1, 0],
  ![2, 0, 0, 2, 3, 0, 0, 2, 0],
  ![0, 1, 1, 1, 0, 3, 2, 0, 1],
  ![0, 0, 2, 0, 0, 2, 3, 0, 2],
  ![1, 1, 0, 1, 2, 0, 0, 3, 1],
  ![0, 1, 1, 0, 0, 1, 2, 1, 3]
]

def LHM : Matrix (Fin 9) (Fin 9) ℤ := ![
  ![1, 0, 0, 0, 0, 0, 0, 0, 0],
  ![1, -1, 0, 0, 0, 0, 0, 0, 0],
  ![0, 1, -1, 0, 0, 0, 0, 0, 0],
  ![1, 1, -2, -1, 0, 0, 0, 0, 0],
  ![-1, 0, 1, 0, 1, 0, 0, 0, 0],
  ![2, -1, -1, 0, -2, 1, 0, 0, 0],
  ![-1, 1, 0, 0, 1, -1, 1, 0, 0],
  ![1, -1, 0, 1, -2, 0, 0, 1, 0],
  ![0, -1, 1, 0, 0, 1, -2, 0, 1]
]

def LHMinv : Matrix (Fin 9) (Fin 9) ℤ := ![
  ![1, 0, 0, 0, 0, 0, 0, 0, 0],
  ![1, -1, 0, 0, 0, 0, 0, 0, 0],
  ![1, -1, -1, 0, 0, 0, 0, 0, 0],
  ![0, 1, 2, -1, 0, 0, 0, 0, 0],
  ![0, 1, 1, 0, 1, 0, 0, 0, 0],
  ![0, 0, 1, 0, 2, 1, 0, 0, 0],
  ![0, 0, 0, 0, 1, 1, 1, 0, 0],
  ![0, 0, 0, 1, 2, 0, 0, 1, 0],
  ![0, 0, 0, 0, 0, 1, 2, 0, 1]
]

def RHM : Matrix (Fin 9) (Fin 9) ℤ := ![
  ![1, -1, -1, 0, -1, 0, 0, 0, 1],
  ![0, 1, 1, -1, -1, 0, 1, -1, -1],
  ![0, 0, 1, 0, 1, 0, -1, 1, 0],
  ![0, 0, 0, 0, 1, 0, 0, -1, -1],
  ![0, 0, 0, 1, 2, 0, -1, 1, 0],
  ![0, 0, 0, 0, 0, 1, 1, 0, 1],
  ![0, 0, 0, 0, 0, 0, 1, -1, -1],
  ![0, 0, 0, 0, 0, 0, 0, 1, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 1]
]

def RHMinv : Matrix (Fin 9) (Fin 9) ℤ := ![
  ![1, 1, 0, 0, 1, 0, 0, 0, 0],
  ![0, 1, -1, 0, 1, 0, -1, 0, 0],
  ![0, 0, 1, -1, 0, 0, 1, -1, 0],
  ![0, 0, 0, -2, 1, 0, 1, -2, -1],
  ![0, 0, 0, 1, 0, 0, 0, 1, 1],
  ![0, 0, 0, 0, 0, 1, -1, -1, -2],
  ![0, 0, 0, 0, 0, 0, 1, 1, 1],
  ![0, 0, 0, 0, 0, 0, 0, 1, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 1]
]

def PHM : Matrix (Fin 9) (Fin 9) ℤ := ![
  ![1, 0, 1, 1, -1, 0, -1, -2, 1],
  ![-1, -1, 0, 0, 0, -2, 0, 0, 1],
  ![0, 1, -1, -1, -1, 0, -1, 2, 1],
  ![1, 0, -1, 0, 1, 0, 0, -2, 1],
  ![-2, 0, 0, 0, 0, 1, 0, -3, 1],
  ![0, 1, 1, 0, 1, 0, 0, 2, 1],
  ![0, -2, 0, 0, 0, 1, 0, 3, 1],
  ![1, 0, 0, -1, 0, 0, 1, -2, 1],
  ![0, 1, 0, 1, 0, 0, 1, 2, 1]
]

def PHM126inv : Matrix (Fin 9) (Fin 9) ℤ := ![
  ![16, -14, -2, 16, -32, -2, 4, 16, -2],
  ![-2, -14, 16, -2, 4, 16, -32, -2, 16],
  ![21, 0, -21, -42, 0, 42, 0, 21, -21],
  ![21, 0, -21, 21, 0, -21, 0, -42, 42],
  ![-21, 0, -21, 42, 0, 42, 0, -21, -21],
  ![0, -42, 0, 0, 21, 0, 21, 0, 0],
  ![-21, 0, -21, -21, 0, -21, 0, 42, 42],
  ![-6, 0, 6, -6, -9, 6, 9, -6, 6],
  ![14, 14, 14, 14, 14, 14, 14, 14, 14]
]

def WHM1 : Matrix (Fin 9) (Fin 9) ℤ := ![
  ![3, 1, 1, 1, 1, 0, 1, 1, 0],
  ![1, 3, 1, 0, 2, 0, 0, 0, 2],
  ![1, 1, 3, 1, 0, 1, 1, 0, 1],
  ![1, 0, 1, 3, 0, 2, 0, 2, 0],
  ![1, 2, 0, 0, 3, 0, 1, 0, 2],
  ![0, 0, 1, 2, 0, 3, 1, 2, 0],
  ![1, 0, 1, 0, 1, 1, 3, 1, 1],
  ![1, 0, 0, 2, 0, 2, 1, 3, 0],
  ![0, 2, 1, 0, 2, 0, 1, 0, 3]
]

def WHM2 : Matrix (Fin 9) (Fin 9) ℤ := ![
  ![15, 9, 9, 9, 9, 6, 9, 9, 6],
  ![9, 19, 9, 2, 17, 1, 6, 1, 17],
  ![9, 9, 15, 9, 6, 9, 9, 6, 9],
  ![9, 2, 9, 19, 1, 17, 6, 17, 1],
  ![9, 17, 6, 1, 19, 1, 9, 2, 17],
  ![6, 1, 9, 17, 1, 19, 9, 17, 2],
  ![9, 6, 9, 6, 9, 9, 15, 9, 9],
  ![9, 1, 6, 17, 2, 17, 9, 19, 1],
  ![6, 17, 9, 1, 17, 2, 9, 1, 19]
]

def JHNC : Matrix (Fin 9) (Fin 9) ℤ := ![
  ![0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 1, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 1, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 3, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 3, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 3, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 7, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 9]
]

def LHUS : Matrix (Fin 9) (Fin 9) ℤ := ![
  ![1, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 1, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 1, 0, 0, 0, 0, 0, 0],
  ![1, 1, -2, -1, 0, 0, 0, 0, 0],
  ![1, 0, -1, 1, -1, 0, 0, 0, 0],
  ![-1, 0, 1, 2, -2, 1, 0, 0, 0],
  ![-2, -2, 4, 0, -1, 2, 1, 0, 0],
  ![0, 1, -1, 3, -1, -1, -1, 1, 0],
  ![-2, -3, 5, -1, 0, 2, 1, 0, 1]
]

def RHUS : Matrix (Fin 9) (Fin 9) ℤ := ![
  ![1, 0, 0, 1, 0, 0, 0, 0, -1],
  ![0, 0, 0, 0, 0, 1, -1, -1, -4],
  ![0, 0, 0, 0, 0, 0, 0, 1, 0],
  ![0, 0, 0, -3, 1, -1, 1, -3, 3],
  ![0, 1, 0, -1, 1, 0, 0, -1, 1],
  ![0, 0, 1, -1, 0, 0, 1, -1, 1],
  ![0, 0, 0, 1, 0, 0, 1, 2, 0],
  ![0, 0, 0, 0, 0, 0, 1, 1, -1],
  ![0, 0, 0, 0, 0, 0, 0, 0, 1]
]

def smithDiag7 : Matrix (Fin 9) (Fin 9) ℤ :=
  Matrix.diagonal ![1, 1, 1, 1, 1, 1, 1, 0, 0]

/-- Balanced-ternary witness `(1, 1, 0, -1, 0, 0, 1, 1, 0)` of `HNC-009-U`. -/
def witnessAHUTernary : Fin 9 → ℤ :=
  ![1, 1, 0, -1, 0, 0, 1, 1, 0]

/-- The three disjoint Boolean exact-one witnesses of `HNC-009-M`. -/
def witnessAHM1 : Fin 9 → Bool := ![false, false, true, false, true, false, false, true, false]
def witnessAHM2 : Fin 9 → Bool := ![false, true, false, true, false, false, true, false, false]
def witnessAHM3 : Fin 9 → Bool := ![true, false, false, false, false, true, false, false, true]

/-- Theorem S8(a): `HNC-009-U` and `HNC-009-M` are connected strict cubic `9 × 9` matrices with
    identical Gram characteristic polynomial `(gramM AHU).charpoly = (gramM AHM).charpoly`,
    identical Gram power traces for every `k : ℕ`, and certified integer Smith normal form
    `diag(1,1,1,1,1,1,1,0,0)` (rank `7`, nullity `2`). -/
theorem S8_nullity_two_spectral_smith_twins :
    (∀ i : Fin 9, ∑ j : Fin 9, AHU i j = 3) ∧
    (∀ j : Fin 9, ∑ i : Fin 9, AHU i j = 3) ∧
    (∀ i : Fin 9, ∑ j : Fin 9, AHM i j = 3) ∧
    (∀ j : Fin 9, ∑ i : Fin 9, AHM i j = 3) ∧
    AHUᵀ * AHU = WHU1 ∧ WHU1 * WHU1 = WHU2 ∧ (∀ i j : Fin 9, 0 < (WHU2 * WHU2) i j) ∧
    AHMᵀ * AHM = WHM1 ∧ WHM1 * WHM1 = WHM2 ∧ (∀ i j : Fin 9, 0 < (WHM2 * WHM2) i j) ∧
    (gramM AHU).charpoly = (gramM AHM).charpoly ∧
    (∀ k : ℕ, Matrix.trace ((gramM AHU) ^ k) = Matrix.trace ((gramM AHM) ^ k)) ∧
    LHU * LHUinv = 1 ∧ LHUinv * LHU = 1 ∧ RHU * RHUinv = 1 ∧ RHUinv * RHU = 1 ∧ LHU * AHU * RHU = smithDiag7 ∧
    LHM * LHMinv = 1 ∧ LHMinv * LHM = 1 ∧ RHM * RHMinv = 1 ∧ RHMinv * RHM = 1 ∧ LHM * AHM * RHM = smithDiag7 ∧
    LHUS * AHU * RHUS = AHM := by
  have hBHU : gramM AHU = BHU := by decide
  have hBHM : gramM AHM = BHM := by decide
  have h1 : PHU * PHU18inv = (18 : ℤ) • (1 : Matrix (Fin 9) (Fin 9) ℤ) := by decide
  have h1' : PHU18inv * PHU = (18 : ℤ) • (1 : Matrix (Fin 9) (Fin 9) ℤ) := by decide
  have h2 : PHM * PHM126inv = (126 : ℤ) • (1 : Matrix (Fin 9) (Fin 9) ℤ) := by decide
  have h2' : PHM126inv * PHM = (126 : ℤ) • (1 : Matrix (Fin 9) (Fin 9) ℤ) := by decide
  have h3 : BHU * PHU = PHU * JHNC := by decide
  have h4 : BHM * PHM = PHM * JHNC := by decide
  have hspec := spectrum_eq_of_int_conj_common BHU BHM JHNC PHU PHU18inv PHM PHM126inv
    18 126 (by norm_num) (by norm_num) h1 h1' h3 h2 h2' h4
  refine ⟨by decide, by decide, by decide, by decide,
          by decide, by decide, by decide,
          by decide, by decide, by decide,
          ?_, ?_,
          by decide, by decide, by decide, by decide, by decide,
          by decide, by decide, by decide, by decide, by decide,
          by decide⟩
  · rw [hBHU, hBHM]; exact hspec.1
  · intro k; rw [hBHU, hBHM]; exact hspec.2 k

/-- Theorem S8(b): Outside the nullity-one domain, `HNC-009-U` has balanced-ternary witness
    `witnessAHUTernary` over `ℤ` and Boolean count `0`, while `HNC-009-M` has Boolean count `3`
    partitioning all nine variables across three disjoint witnesses; `frontierCount` decides
    and counts both pairs (`PST-009` and `HNC-009`) directly. -/
theorem S8_frontier_resolves_nullity_one_and_two :
    (∀ j : Fin 9, witnessAHUTernary j ∈ ({-1, 0, 1} : Set ℤ)) ∧
    (∀ i : Fin 9, ∑ j : Fin 9, AHU i j * witnessAHUTernary j = 1) ∧
    frontierCount 9 9 AUNat = 0 ∧
    frontierCount 9 9 ASNat = 1 ∧
    frontierCount 9 9 AHUNat = 0 ∧
    frontierCount 9 9 AHMNat = 3 ∧
    isExactOneModel AHMNat witnessAHM1 = true ∧
    isExactOneModel AHMNat witnessAHM2 = true ∧
    isExactOneModel AHMNat witnessAHM3 = true ∧
    witnessAHM1 ≠ witnessAHM2 ∧ witnessAHM1 ≠ witnessAHM3 ∧ witnessAHM2 ≠ witnessAHM3 := by
  rw [S7_frontierCount_eq_exactOneCount, S7_frontierCount_eq_exactOneCount,
      S7_frontierCount_eq_exactOneCount, S7_frontierCount_eq_exactOneCount,
      exactOneCount_eq_tree, exactOneCount_eq_tree, exactOneCount_eq_tree, exactOneCount_eq_tree]
  refine ⟨?_, by decide, by decide, by decide, by decide, by decide,
          by decide, by decide, by decide, by decide, by decide, by decide⟩
  intro j; fin_cases j <;> simp [witnessAHUTernary]

end SpectralTwins
