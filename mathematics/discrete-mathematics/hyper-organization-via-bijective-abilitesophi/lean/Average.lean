import Phase

noncomputable section
namespace Abilitesophi.Relative
open Real Finset
open scoped InnerProductSpace
variable {I H Q : Type} [Fintype I] [NormedAddCommGroup Q] [InnerProductSpace ℂ Q]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] {n m : ℕ}

omit [Fintype I] in
theorem uniform (O : Family I Q) (R : Fin m → I → I → ℂ) (D : ℝ)
    (hm : 0 < m) (h : ∀ k, Has O (R k) D) :
    Has O (fun i l => (↑(m:ℝ) : ℂ)⁻¹ * ∑ k, R k i l) D := by
  have s (a : Finset (Fin m)) : Has O (∑ k ∈ a, R k) (a.card * D) := by
    induction a using Finset.induction_on with
    | empty => simpa using zero O
    | @insert k a hk ih =>
      rw [sum_insert hk,card_insert_of_notMem hk,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm (_*D)]
      exact (h k).add ih
  have t := (s univ).scale (m:ℝ)⁻¹ (by positivity)
  rw [card_univ,Fintype.card_fin,inv_mul_cancel_left₀ (by positivity : (m:ℝ) ≠ 0)] at t
  convert t using 1
  funext i l
  simp only [Pi.smul_apply,Complex.real_smul,Complex.ofReal_inv,Finset.sum_apply]

def target (a : ℝ) (u : Fin m → ℝ) : EuclideanSpace ℂ (Fin m) :=
  WithLp.toLp 2 fun k => ((↑(√(m:ℝ)):ℂ)⁻¹ * ph a (u k))

theorem target_gram (a b : ℝ) (u : Fin m → ℝ) :
    ⟪target a u,target b u⟫_ℂ =
    (↑(m:ℝ):ℂ)⁻¹ * ∑ k, ph (b-a) (u k) := by
  rw [PiLp.inner_apply,Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  change ⟪(↑(√(m:ℝ)):ℂ)⁻¹ * ph a (u k), (↑(√(m:ℝ)):ℂ)⁻¹ * ph b (u k)⟫_ℂ = _
  rw [RCLike.inner_apply,map_mul,map_inv₀,Complex.conj_ofReal]
  have h : (↑(m:ℝ):ℂ) = (↑(√(m:ℝ)):ℂ)^2 := by
    rw [← Complex.ofReal_pow,Real.sq_sqrt (by positivity)]
  rw [h,← phase_product,← inv_pow]
  ring

theorem target_unit (a : ℝ) (u : Fin m → ℝ) (hm : 0 < m) :
    ‖target a u‖ = 1 := by
  have h := target_gram a a u
  have hn : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  rw [inner_self_eq_norm_sq_to_K] at h
  have hc : ((‖target a u‖:ℂ)^2) = 1 := by
    simpa [ph,hn] using h
  have hh : ‖target a u‖^2 = 1 := by exact_mod_cast hc
  nlinarith [norm_nonneg (target a u)]

theorem full_gram (O : Family I (Reg n H)) (s : Reg n H) (hs : ‖s‖ = 1)
    (hn : 2 ≤ (n:ℝ)) (t : ℝ) (ht : 0 < t) (u : Fin m → ℝ) (hm : 0 < m)
    (hu : ∀ k, 0 ≤ u k) (hut : ∀ k, u k ≤ t) :
    let T := fun i => target (S (column O s) i) u
    Has O (fun i l => 1 - ⟪T i,T l⟫_ℂ) (18 * √(n*t) + 16*t*log n + 3) := by
  intro T
  let S' := S (column O s)
  have h := uniform O (fun k i l => 1 - ph (S' l - S' i) (u k)) _ hm
      (fun k => per_phase O s hs hn t ht (u k) (hu k) (hut k))
  convert h using 1
  funext i l
  have hn' : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  simp only [T,target_gram,Finset.sum_sub_distrib,Finset.sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul,mul_one,mul_sub,Complex.ofReal_natCast,inv_mul_cancel₀ hn']
  rfl

end Abilitesophi.Relative
