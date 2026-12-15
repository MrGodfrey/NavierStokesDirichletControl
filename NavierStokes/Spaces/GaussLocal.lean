module

public import NavierStokes.Spaces.GaussGraph
public import NavierStokes.Spaces.AreaSurface
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Directional Gauss identity in a graph chart
-/

@[expose] public section

open Set Filter MeasureTheory Submodule
open scoped RealInnerProductSpace ContDiff

noncomputable section

namespace NavierStokes.Domain.Gauss

variable {d : ℕ} {D : Domain d} {n : Point d} {f : Point d → ℝ}

theorem line_deriv_integral (hn : ‖n‖ = 1) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (w : Plane n) (b : ℝ) :
    (∫ t in Iio b, fderiv ℝ f (line w t) n) = f (line w b) := by
  have hs : ContDiff ℝ 1 (line w) := contDiff_const.add (contDiff_id.smul contDiff_const)
  have hi : Topology.IsClosedEmbedding (line w) := by
    have h : Isometry (line w) := by
      apply Isometry.of_dist_eq
      intro t s
      rw [line,line,dist_add_left,dist_eq_norm,← sub_smul,norm_smul,hn,mul_one,dist_eq_norm]
    exact h.isClosedEmbedding
  have he : (fun t => fderiv ℝ f (line w t) n) = deriv (f ∘ line w) := by
    funext t
    have hd : HasDerivAt (line w) n t := by
      unfold line
      have H := ((hasDerivAt_id' t).smul_const n).const_add w.val
      rw [one_smul] at H
      exact H
    rw [fderiv_comp_deriv _ (hf.differentiable (by simp) _) hd.differentiableAt,hd.deriv]
  rw [he,Measure.restrict_congr_set Iio_ae_eq_Iic]
  exact HasCompactSupport.integral_Iic_deriv_eq ((hf.of_le (by simp)).comp hs)
    (hc.comp_isClosedEmbedding hi) b

namespace Graph

variable (G : Graph D n)

theorem line_part (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (hs : tsupport f ⊆ G.patch) (w : Plane n) :
    (∫ t, D.carrier.indicator (fun x => fderiv ℝ f x n) (line w t)) =
      G.base.indicator (fun p => f (G.F p)) w := by
  have he (t : ℝ) (h : line w t ∈ G.patch) :
      w ∈ G.base ∧ (line w t ∈ D.carrier ↔ t < ⟪n,G.F w⟫) := by
    have H := G.inside _ h
    have H' := G.projected h
    rw [height_line G.unit,proj_line G.unit] at H
    rw [proj_line G.unit] at H'
    exact ⟨H',H⟩
  by_cases hw : w ∈ G.base
  · rw [indicator_of_mem hw]
    have hw' : line w ⟪n,G.F w⟫ = G.F w := by
      simpa only [G.inverse w hw] using split G.unit (G.F w)
    refine Eq.trans ?_ ((line_deriv_integral G.unit hf hc w ⟪n,G.F w⟫).trans (congrArg f hw'))
    rw [← integral_indicator measurableSet_Iio]
    apply integral_congr_ae
    filter_upwards with t
    by_cases h : line w t ∈ tsupport f
    · by_cases ht : t < ⟪n,G.F w⟫
      · rw [indicator_of_mem ((he t (hs h)).2.mpr ht),indicator_of_mem (mem_Iio.mpr ht)]
      · rw [indicator_of_notMem (mt (he t (hs h)).2.mp ht),
          indicator_of_notMem (show t ∉ Iio ⟪n,G.F w⟫ from ht)]
    · simp [indicator,fderiv_of_notMem_tsupport ℝ h]
  · rw [indicator_of_notMem hw]
    apply integral_eq_zero_of_ae
    filter_upwards with t
    have h : line w t ∉ tsupport f := fun h => hw (he t (hs h)).1
    simp [indicator,fderiv_of_notMem_tsupport ℝ h]

theorem volume_part (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (hs : tsupport f ⊆ G.patch) :
    (∫ x, fderiv ℝ f x n ∂D.bulk) = ∫ w in G.base, f (G.F w) := by
  have hi : Integrable (D.carrier.indicator (fun x => fderiv ℝ f x n)) :=
    (((hf.continuous_fderiv (by simp)).clm_apply continuous_const).integrable_of_hasCompactSupport
      (hc.fderiv_apply ℝ n)).indicator D.isOpen.measurableSet
  rw [bulk,← integral_indicator D.isOpen.measurableSet,integral_cylinder G.unit hi,
    ← integral_indicator G.open_base.measurableSet]
  exact integral_congr_ae (ae_of_all _ (G.line_part hf hc hs))

theorem surface_part [NeZero d] (hs : tsupport f ⊆ G.patch) :
    (∫ x, f x * ⟪D.normal x,n⟫ ∂D.surface) =
      (Area.surfaceScale d : ℝ) * ∫ w in G.base, f (G.F w) := by
  have hd : Module.finrank ℝ (Plane n) = d-1 := by
    have hp : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr (NeZero.ne d)
    let _ : Fact (Module.finrank ℝ (Point d) = (d-1)+1) :=
      ⟨by rw [finrank_euclideanSpace_fin, Nat.sub_add_cancel hp]⟩
    exact finrank_orthogonal_span_singleton
      (show n ≠ 0 from norm_ne_zero_iff.mp (G.unit.trans_ne one_ne_zero))
  rw [← setIntegral_eq_integral_of_ae_compl_eq_zero (s := G.F '' G.base),
    Area.integral_surface D hd G.open_base G.smooth G.inj G.inj_deriv G.wall,smul_eq_mul]
  · congr 1
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem G.open_base.measurableSet] with w hw
    rw [smul_eq_mul,mul_left_comm,G.jac w hw,mul_one]
  · filter_upwards [D.ae_boundary] with x hx
    intro hn
    have h : x ∉ tsupport f := fun ht => hn (G.covers ⟨hs ht,hx⟩)
    rw [image_eq_zero_of_notMem_tsupport h,zero_mul]

theorem direction [NeZero d] (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (hs : tsupport f ⊆ G.patch) :
    (∫ x, f x * ⟪D.normal x,n⟫ ∂D.surface) =
      (Area.surfaceScale d : ℝ) * ∫ x, fderiv ℝ f x n ∂D.bulk := by
  rw [G.surface_part hs,G.volume_part hf hc hs]

end Graph
end NavierStokes.Domain.Gauss
