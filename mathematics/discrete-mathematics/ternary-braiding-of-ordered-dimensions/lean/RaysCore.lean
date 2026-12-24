import RaysFacts
noncomputable section
namespace Thread.Rays
variable {n : ℕ}

theorem r_apply (u v z : Space n) : r u v z = inner ℂ v z • u := rfl

theorem e_norm (b : Bool) (i : Fin n) : ‖e b i‖ = 1 := (orthonormal_e n b).1 i

theorem K_e (w : Fin n) (b : Bool) (i : Fin n) :
    K w (e b i) = (∑ j, e b j) - (n : ℂ) • e b i +
      (if i = w then (n : ℂ) • e b i else 0) + (if b then 0 else ∑ j, a n j) := by
  by_cases hi : i = w
  · subst i
    cases b <;>
      simp [K, K0, C_e, C_a, F_e, r_apply, sb, sa, sum_inner,
        inner_e_e, inner_a_e, map_sum,e_norm]
  · cases b <;>
      simp [K, K0, C_e, C_a, F_e, r_apply, sb, sa, sum_inner,
        inner_e_e, inner_a_e, map_sum,hi,Ne.symm hi]

theorem K_a (w : Fin n) (j : Fin 3) :
    K w (a n j) = (∑ i : Fin n, e false i) - a n j := by
  simp [K, K0, C_e, C_a, F_a, r_apply, sb, sa, sum_inner, inner_e_a, inner_a_a,
    map_sum]
  module

end Thread.Rays
