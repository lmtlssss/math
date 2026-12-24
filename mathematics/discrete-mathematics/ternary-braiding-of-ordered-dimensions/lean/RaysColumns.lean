import RaysJunction
import RaysCore

/-! Matrix columns of the full three-ray operator. At each ray site the
two neighboring sites have unit coupling. The head meets the bright core. -/
noncomputable section
open Submodule InnerProductSpace
namespace Thread.Rays
variable {n : ℕ}

theorem backward_ray (n : ℕ) (j : Fin 3) (k : ℕ) :
    L n (ray n j (k+1)) = ray n j k := by
  apply lp.ext
  funext x
  change ray n j (k+1) (step x) = ray n j k x
  rcases x with ⟨b,i⟩ | ⟨l,m⟩ <;> simp [ray,lp.single_apply,Pi.single_apply,step]

theorem forward_ray (n : ℕ) (j : Fin 3) (k : ℕ) :
    star (L n) (ray n j k) = ray n j (k+1) := by
  apply ext_inner_right ℂ
  intro z
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
  simp only [ray,lp.inner_single_left]
  rfl

theorem tail_in_D (n : ℕ) (j : Fin 3) (k : ℕ) :
    D n (ray n j (k+1)) = ray n j (k+1) := by
  rw [D_apply,C_tail,sub_zero]

theorem tail_outside_F (n : ℕ) (j : Fin 3) (k : ℕ) :
    (F n).starProjection (ray n j (k+1)) = 0 := by
  rw [← F_C,C_tail,map_zero]

theorem ray_decompose (n : ℕ) (j : Fin 3) (k : ℕ) :
    (F n).starProjection (ray n j k) + D n (ray n j k) = ray n j k := by
  cases k with
  | zero =>
    change (F n).starProjection (a n j) + D n (a n j) = a n j
    rw [F_a,D_apply,C_a,sub_self,add_zero]
  | succ k => rw [tail_outside_F,tail_in_D,zero_add]

theorem H_tail (w : Fin n) (j : Fin 3) (k : ℕ) :
    H w (ray n j (k+1)) =
      ray n j k + ray n j (k+2) - ((n : ℂ)-1) • ray n j (k+1) := by
  have hk : K w (ray n j (k+1)) = 0 := by
    simp only [K,mul_apply_eq_comp,C_tail,map_zero]
  simp only [H,add_apply,sub_apply,
    smul_apply,mul_apply_eq_comp,hk,tail_in_D,tail_outside_F,
    map_zero,zero_add,add_zero,backward_ray,forward_ray,ray_decompose]

theorem H_e (w : Fin n) (b : Bool) (i : Fin n) :
    H w (e b i) = (∑ j, e b j) - (n : ℂ) • e b i +
      (if i = w then (n : ℂ) • e b i else 0) + (if b then 0 else ∑ j, a n j) := by
  have h := H_C w (e b i)
  rw [C_e, K_e, F_e, map_zero, map_zero, add_zero] at h
  exact h

theorem H_a (w : Fin n) (j : Fin 3) :
    H w (a n j) = (∑ i, e false i) - a n j + ray n j 1 := by
  have h := H_C w (a n j)
  rw [C_a, K_a, F_a, show star (L n) (a n j) = ray n j (0+1) from forward_ray n j 0,
    tail_in_D] at h
  exact h

end Thread.Rays
