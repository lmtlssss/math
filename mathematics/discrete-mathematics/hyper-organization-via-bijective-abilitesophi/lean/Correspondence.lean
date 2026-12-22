import Records

/-! Section 20. Equal inventories and two separate catalogues do not
determine the ordered words or the matching between frames. -/
namespace Abilitesophi.Records

theorem letters :
    "from".toList ≠ "form".toList ∧ List.Perm "from".toList "form".toList := by
  constructor
  · decide
  · exact List.Perm.cons 'f' (List.Perm.swap 'o' 'r' ['m'])

theorem inventory (letter : Char) :
    "from".toList.count letter = "form".toList.count letter :=
  letters.2.count_eq letter

theorem catalogues {A B : Type} [DecidableEq A] [DecidableEq B]
    (n : ℕ) (x : Fin n → A) (y : Fin n → B) (p : Equiv.Perm (Fin n)) (a : A) (b : B) :
    (∑ i, if (x i,y (p i)).1 = a then 1 else 0 : ℕ) = (∑ i, if (x i,y i).1 = a then 1 else 0 : ℕ) ∧
    (∑ i, if y (p i) = b then 1 else 0 : ℕ) = (∑ i, if y i = b then 1 else 0 : ℕ) := by
  exact ⟨rfl, Equiv.sum_comp p (fun i => if y i = b then 1 else 0)⟩

theorem clock_both_ways {last t : ℕ} (h : t ≤ last) :
    min t (2*last-t) + 1 = t+1 ∧ min (2*last-t) (2*last-(2*last-t))+1 = t+1 ∧
    (t < last → t ≠ 2*last-t) := by omega

end Abilitesophi.Records
