import Scale
import BitCalls

/-! The composition test with a concrete bit oracle. An integer number of
marks per row on average permits tables at every sufficiently large width. -/
noncomputable section
namespace Abilitesophi.BitCalls
open RowTable Real Finset

theorem populated (N t : ℕ) (ht : t ≤ N^2) :
    ∃ f : Table N → Bool, (Marked.count f true:ℝ) = (t:ℝ)*N := by
  obtain ⟨s,_,hs⟩ := exists_subset_card_eq (show t*N ≤ (univ : Finset (Table N)).card by
      simpa [Table,Nat.mul_comm t N] using Nat.mul_le_mul_left N ht)
  refine ⟨fun i => decide (i ∈ s),?_⟩
  have he : (univ.filter fun j : Table N => decide (j ∈ s) = true) = s := by
    ext j
    simp
  rw [Marked.count,he,hs,Nat.cast_mul]

theorem composition (c : ℝ) (t : ℕ) (hc : 0 < c) (ht : 0 < t) :
    ∃ C : ℕ, 0 < C ∧ ∀ a : ℝ, 0 < a → ∃ B : ℕ, ∀ N : ℕ, B ≤ N →
    let q := Marked.chosen ((t:ℝ) / (N:ℝ)^2)
    let l := C*N
    (∃ f : Table N → Bool, (Marked.count f true:ℝ) = (t:ℝ)*N) ∧
    (↑(12*l*(trial (Table N) q).calls:ℕ):ℝ) < a * √(N:ℝ) * (N:ℝ)^2 ∧
    ∀ f : Table N → Bool, (Marked.count f true:ℝ) = (t:ℝ)*N →
    (2:ℝ)/3 ≤ repeatTrial f q (12*l) l (good f c l) := by
  obtain ⟨C,K,N₀,cp,_,run⟩ := experiment c (t:ℝ) hc (by positivity)
  refine ⟨C,cp,fun a ha => ?_⟩
  obtain ⟨B,b⟩ := Scale.powers (K:=K) ha
  refine ⟨max t (max N₀ B),?_⟩
  intro N hn q l
  obtain ⟨w,v⟩ := max_le_iff.mp hn
  obtain ⟨x,y⟩ := max_le_iff.mp v
  obtain ⟨g,hg⟩ := populated N t (by nlinarith)
  exact ⟨⟨g,hg⟩,(run N x g hg).1.trans_lt (b N y),fun f h => (run N x f h).2⟩

end Abilitesophi.BitCalls
