import Relative

noncomputable section
namespace Abilitesophi.Relative
open Real Finset Labels Assembly
open scoped InnerProductSpace
variable {I K H : Type} [Fintype K] [NormedAddCommGroup H] [InnerProductSpace ℂ H] {n : ℕ}
abbrev Reg (n : ℕ) (H : Type) [NormedAddCommGroup H] := ArraySpace (Fin n) H

def column (O : Family I (Reg n H)) (s : Reg n H) (i : I) (j : Fin n) := (O i s) j

def fwd (x : I → Fin n → H) (W : I → Fin n → K → ℝ) (B : I → K → ℝ) (i l : I) :=
  ∑ j, Labels.read (x i j) (x l j) (W i j) (B l)

theorem single_side (O : Family I (Reg n H)) (s : Reg n H) (hs : ‖s‖ = 1)
    (W : I → Fin n → K → ℝ) (B : I → K → ℝ)
    (hb : ∀ i, ∑ k, B i k ^ 2 = 1)
    (d : ℝ) (hd : 0 < d)
    (hw : ∀ i, ∑ j, ∑ k, ‖(W i j k:ℂ) • dir (column O s i j)‖^2 ≤ d^2) :
    Has O (fwd (column O s) W B) d := by
  let u : I → K → Reg n H := fun i k => WithLp.toLp 2
    (fun j => (W i j k:ℂ) • dir (column O s i j))
  let v : I → K → Reg n H := fun i k => (B i k:ℂ) • s
  have hu (i : I) : ∑ k, ‖u i k‖^2 ≤ d^2 := by
    simp only [PiLp.norm_sq_eq_of_L2]
    rw [sum_comm]
    exact hw i
  have hv (i : I) : ∑ k, ‖v i k‖^2 ≤ 1 := by
    simp only [v,norm_smul,hs,mul_one,Complex.norm_real,Real.norm_eq_abs,sq_abs,hb,le_refl]
  have e : fwd (column O s) W B = (fun i l => ∑ k, entry O i l (u i k) (v l k)) := by
    funext i l
    unfold fwd Labels.read
    rw [sum_comm]
    refine sum_congr rfl fun k _ => ?_
    simp only [entry,v,map_smul,← smul_sub,PiLp.inner_apply]
    rfl
  rw [e]
  exact balance u v O d hd hu hv

variable [Fintype I]

def z (x : I → Fin n → H) (i : I) :=
  fieldAt (fun j => ‖x i j‖) (fun j => norm_nonneg (x i j))

def S (x : I → Fin n → H) (i : I) := -(∑ j, ‖x i j‖^2 * log (‖x i j‖^2))

def dist2 (x : I → Fin n → H) (i l : I) := ‖z x i - z x l‖^2

def gaussian (x : I → Fin n → H) (r : ℝ) (i l : I) :=
  exp (-(r/2)*dist2 x i l)

theorem setup (O : Family I (Reg n H)) (s : Reg n H) (hs : ‖s‖ = 1)
    (hn : 2 ≤ (n:ℝ)) (r : ℝ) (hr : 0 < r) :
    let x := column O s
    Has O (fun i l => (↑(gaussian x r i l * dist2 x i l):ℂ)) (2 * Gram.radial n r) := by
  intro x
  obtain ⟨B,W,hb,hw,hp⟩ := Labels.finite_setup x hr
  have hn' : 0 < (n:ℝ) := by linarith
  have e : Has O (fwd x W B) (Gram.radial n r) := by
    apply single_side O s hs W B hb _ (by unfold Gram.radial; positivity)
    intro i
    have hlim (j : Fin n) : ∑ k, ‖(W i j k:ℂ) • dir (x i j)‖^2 ≤ (4/3)/r := by
      by_cases h : x i j = 0
      · simp [h,dir]
        positivity
      · exact (hw i j).trans_eq (by rw [Radial.norm_V (norm_pos_iff.mpr h)])
    have t := Finset.sum_le_sum (s:=univ) (fun j _ => hlim j)
    apply t.trans_eq
    rw [sum_const, card_univ,Fintype.card_fin,nsmul_eq_mul,Gram.radial,
      Real.sq_sqrt (by positivity)]
    field_simp
  have key : (fun i l => (↑(gaussian x r i l * dist2 x i l):ℂ)) =
      fwd x W B + (fun i l => starRingEnd ℂ (fwd x W B l i)) := by
    funext i l
    simpa only [gaussian,dist2,z,fwd,Pi.add_apply,sum_add_distrib,map_sum] using (hp i l).symm
  rw [key,two_mul]
  exact e.add e.swap

theorem entropy (O : Family I (Reg n H)) (s : Reg n H) (hs : ‖s‖ = 1)
    (hn : 2 ≤ (n:ℝ)) (r : ℝ) (hr : 0 < r) :
    let x := column O s
    Has O (fun i l => (↑(gaussian x r i l * (S x l - S x i)):ℂ))
      (2 * √(2*(1+log n)^2 + 8 + n/r)) := by
  intro x
  obtain ⟨B,W,hb,hw,hp⟩ := Labels.finite_entropy x hr
  have e : Has O (fwd x W B) (√(2*(1+log n)^2 + 8 + n/r)) := by
    apply single_side O s hs W B hb _ (by positivity)
    intro i
    have hlim (j : Fin n) : ∑ k, ‖(W i j k:ℂ) • dir (x i j)‖^2 ≤
        ‖x i j‖^2 * (1+log (‖x i j‖^2))^2 + 1/r := by
      by_cases h : x i j = 0
      · simp [h,dir]
        positivity
      · exact (hw i j).trans_eq (by rw [Radial.norm_U (norm_pos_iff.mpr h),mul_pow])
    have t := Finset.sum_le_sum (s:=univ) (fun j _ => hlim j)
    have total : ∑ j, ‖x i j‖^2 = 1 := by
      change ∑ j, ‖(O i s) j‖^2 = 1
      rw [← PiLp.norm_sq_eq_of_L2,LinearIsometryEquiv.norm_map,hs,one_pow]
    apply t.trans
    rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
      ← mul_div_assoc,mul_one,Real.sq_sqrt (by positivity)]
    exact add_le_add_left (Witness.entropy_norm (by linarith : 1 ≤ (n:ℝ))
      (fun j => ‖x i j‖^2) (fun _ => sq_nonneg _) total) _
  have key : (fun i l => (↑(gaussian x r i l * (S x l - S x i)):ℂ)) =
      fwd x W B + -(fun i l => starRingEnd ℂ (fwd x W B l i)) := by
    funext i l
    simpa only [gaussian,dist2,z,fwd,Pi.add_apply,Pi.neg_apply,S,neg_sub_neg,
       sum_sub_distrib,map_sum,← sub_eq_add_neg] using (hp i l).symm
  rw [key,two_mul]
  exact e.add e.swap.neg

end Abilitesophi.Relative
