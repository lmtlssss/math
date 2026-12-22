import Relative
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.Convex.Intrinsic
import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-! The cone of finite witnesses. A limit gives a finite witness at any
strictly larger cost, by perturbing into relative interior and cancelling
the perturbation. No choice of measurable feature vectors is needed. -/
noncomputable section
namespace Abilitesophi.Relative
open Set MeasureTheory Real
variable {I Q : Type} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q]
abbrev Point (I : Type) := (I → I → ℂ) × ℝ
def cone (O : Family I Q) : Set (Point I) := {p | Has O p.1 p.2}

theorem cone_convex (O : Family I Q) : Convex ℝ (cone O) := by
  intro x hx y hy a b ha hb _
  exact ((show Has O x.1 x.2 from hx).scale a ha).add ((show Has O y.1 y.2 from hy).scale b hb)

variable [Fintype I] {O : Family I Q}

theorem absorb {z y : Point I} (hz : z ∈ intrinsicInterior ℝ (cone O))
    (hy : y ∈ closure (cone O)) {c : ℝ} (hc : 0 < c) :
    c • z + y ∈ cone O := by
  have h1 : 0 < c+1 := by linarith
  have hy' : y ∈ intrinsicClosure ℝ (cone O) := by rwa [intrinsicClosure_eq_closure]
  have hs : (c/(c+1)) • z + (1/(c+1)) • y ∈ openSegment ℝ z y := by
    refine ⟨_,_, by positivity,by positivity,?_,rfl⟩
    rw [← add_div,div_self h1.ne']
  have ht := intrinsicInterior_subset ((cone_convex O).openSegment_intrinsicInterior_intrinsicClosure_subset_intrinsicInterior hz hy' hs)
  have scale {v : Point I} (hv : v ∈ cone O) : (c+1) • v ∈ cone O :=
    (show Has O v.1 v.2 from hv).scale _ h1.le
  have hm := scale ht
  rwa [smul_add,smul_smul,smul_smul,mul_div_cancel₀ _ h1.ne',mul_div_cancel₀ _ h1.ne',one_smul] at hm

theorem finite_limit {R : I → I → ℂ} {D δ : ℝ} (hd : 0 < δ)
    (h : (R,D) ∈ closure (cone O)) : Has O R (D+δ) := by
  obtain ⟨⟨P,d⟩,hz⟩ := (intrinsicInterior_nonempty (cone_convex O)).mpr
      (show (cone O).Nonempty from ⟨(0,0),zero O⟩)
  have hp : Has O P d := (show (P,d) ∈ cone O from intrinsicInterior_subset hz)
  let c := δ / (2*(|d|+1))
  have hc : 0 < c := by unfold c; positivity
  have g : Has O (c • P + R) (c*d+D) := absorb hz h hc
  have hsum := g.add (hp.neg.scale c hc.le)
  rw [smul_neg,add_right_comm,add_neg_cancel,zero_add] at hsum
  apply hsum.mono
  have budget : c * (2*(|d|+1)) = δ := div_mul_cancel₀ _ (by positivity)
  linarith [mul_le_mul_of_nonneg_left (le_abs_self d) hc.le]

theorem integrate {t : ℝ} (ht : 0 < t) (f : ℝ → I → I → ℂ) (d : ℝ → ℝ)
    (hf : Continuous f) (hd : IntegrableOn d (Ioc 0 t))
    (h : ∀ r ∈ Ioc 0 t, Has O (f r) (d r)) {δ : ℝ} (he : 0 < δ) :
    Has O (fun i l => ∫ r in (0:ℝ)..t, f r i l) ((∫ r in (0:ℝ)..t, d r)+δ) := by
  let s := Ioc 0 t
  let F := fun r => (f r,d r)
  have hi : IntegrableOn f s := (hf.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have hm : volume s ≠ 0 := by simp [s,Real.volume_Ioc,ht]
  have ht' : volume s ≠ ⊤ := by simp [s,Real.volume_Ioc]
  have hme : ∀ᵐ r ∂volume.restrict s, F r ∈ closure (cone O) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    exact subset_closure (h r hr)
  have ha := (cone_convex O).closure.set_average_mem (μ := volume) (t := s) (f := F) isClosed_closure hm ht' hme
    (show IntegrableOn F s volume from Integrable.prodMk (μ := volume.restrict s) hi hd)
  have hg : (∫ r in s, F r) ∈ closure (cone O) := by
    rw [← measure_smul_setAverage F ht']
    apply map_mem_closure (f := fun v : Point I => volume.real s • v) (by fun_prop) ha
    intro v hv
    exact (show Has O v.1 v.2 from hv).scale _ measureReal_nonneg
  unfold F at hg
  rw [integral_pair hi hd] at hg
  have eq : (fun i l => ∫ r in (0:ℝ)..t, f r i l) = ∫ r in s, f r := by
    funext i l
    rw [intervalIntegral.integral_of_le ht.le]
    have ai (i : I) : IntegrableOn (fun r => f r i) s :=
      ((show Continuous (fun r => f r i) by fun_prop).integrableOn_Icc).mono_set Ioc_subset_Icc_self
    have bi (j : I) : IntegrableOn (fun r => f r i j) s :=
      ((show Continuous (fun r => f r i j) by fun_prop).integrableOn_Icc).mono_set Ioc_subset_Icc_self
    rw [eval_integral ai i,eval_integral bi l]
  rw [eq,intervalIntegral.integral_of_le ht.le]
  exact finite_limit he hg

end Abilitesophi.Relative
