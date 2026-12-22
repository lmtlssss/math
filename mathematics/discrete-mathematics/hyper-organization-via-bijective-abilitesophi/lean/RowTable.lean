import Retry
import FlatStart
import Acceptance
import Costs

/-! Bit-table comparison. The number of sign queries per trial depends only
on the public dimensions and the promised marked fraction. Verification costs
one more bit query. The cap is deterministic, independent of the outcomes. -/
noncomputable section
namespace Abilitesophi.RowTable
open Retry Marked Real Concentration Finset

variable {N : ℕ}
abbrev Table (N : ℕ) := Fin N × Fin (N^2)
def hits (f : Table N → Bool) (i : Fin N) :=
  (univ.filter fun j => f j = true).filter (fun j => j.1 = i)
def rowLaw (f : Table N → Bool) (i : Fin N) :=
  ((hits f i).card:ℝ) / count f true

theorem prob (f : Table N → Bool) (h : 0 < count f true) :
    (∀ i, 0 ≤ rowLaw f i) ∧ ∑ i, rowLaw f i = 1 := by
  constructor
  · intro i; unfold rowLaw; positivity
  unfold rowLaw
  rw [← sum_div]
  have e : (∑ i, ((hits f i).card:ℝ)) = (count f true:ℝ) := by
    simpa [hits,count] using (sum_fiberwise (univ.filter fun j => f j = true)
      Prod.fst (fun _ : Table N => (1:ℝ)))
  rw [e,div_self (by positivity)]

def good (f : Table N → Bool) (c : ℝ) (l : ℕ) (xs : List (Fin N)) : ℝ :=
  if |Sampling.empirical l xs - ∑ i, atom (rowLaw f i)| ≤ c then 1 else 0

theorem experiment (c t : ℝ) (hc : 0 < c) (ht : 0 < t) :
    ∃ (C : ℕ) (K : ℝ) (N₀ : ℕ), 0 < C ∧ 0 < K ∧
    ∀ N : ℕ, N₀ ≤ N →
    let q := chosen (t / (N:ℝ)^2)
    let l := C*N
    ∀ f : Table N → Bool, (count f true:ℝ) = t*N →
    12*(l:ℝ)*(q+1) ≤ K * (N:ℝ)^2 ∧
    ∃ (p : ℝ) (hr : ∀ i, 0 ≤ rowLaw f i) (sum : ∑ i, rowLaw f i = 1),
      1/2 ≤ p ∧ p ≤ 1 ∧
      (∀ i, (∑ j ∈ hits f i,
        (Marked.run f (fun _ => 1/√(Fintype.card (Table N):ℝ)) q j)^2) = p * rowLaw f i) ∧
      (2:ℝ)/3 ≤ collect (weighted (rowLaw f) hr sum) p (12*l) l (good f c l) := by
  obtain ⟨C,K,N₀,cp,kp,n₀,h⟩ := Costs.uniform c t hc ht
  refine ⟨C,K,N₀,cp,kp,?_⟩
  intro N hn q l f total
  obtain ⟨hb,hv,hhalf,price⟩ := h N hn
  have np : 0 < N := n₀.trans_le hn
  have lp : 0 < l := Nat.mul_pos cp np
  have nn : (0:ℝ) < N := by positivity
  have e : (Fintype.card (Table N):ℝ) = (N:ℝ)*N^2 := by simp [Table]
  have ne : 0 < (Fintype.card (Table N):ℝ) := by rw [e]; positivity
  have eq : (count f true:ℝ) / (Fintype.card (Table N):ℝ) = t / (N:ℝ)^2 := by
    rw [e,total]
    field_simp
  have pos : 0 < count f true := by
    have : (0:ℝ) < count f true := by rw [total]; positivity
    exact_mod_cast this
  have half : count f true ≤ count f false := by
    rw [← eq,div_le_iff₀ ne] at hhalf
    have r : (count f true:ℝ) ≤ count f false := by linarith [population f]
    exact_mod_cast r
  obtain ⟨j,p,hj,budget,a,b,s⟩ := flat f pos half
  rw [eq] at hj budget
  subst j
  obtain ⟨hr,hs⟩ := prob f pos
  refine ⟨price _ budget,p,hr,hs,a,b,fun i => s _ (fun u hu =>
    (mem_filter.mp (mem_filter.mp hu).1).2),?_⟩
  let L := weighted (rowLaw f) hr hs
  have acc : 5/6 ≤ (iid L l).E (good f c l) := Acceptance.success _ hr hs hc lp hb hv
  have loss := cost L a b (12*l) l (good f c l)
    (by intro x; unfold good; split <;> norm_num)
    (by intro x; unfold good; split <;> norm_num)
  have d : (2:ℝ)*l/((↑(12*l:ℕ):ℝ)+1) ≤ 1/6 := by
    rw [div_le_iff₀ (by positivity)]
    push_cast
    linarith
  change (2:ℝ)/3 ≤ collect L p (12*l) l (good f c l)
  linarith only [acc,loss,d]

end Abilitesophi.RowTable
