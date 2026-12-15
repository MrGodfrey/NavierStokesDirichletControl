module

public import NavierStokes.Spaces.TraceMeasure
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A one-dimensional trace bound on the chart cylinders

Apply the fundamental theorem to (r-t)u(t). Multiplying the resulting
norm estimate by twice the initial norm lets Young's inequality absorb
half the left side. This works for Banach-valued fields.
-/

@[expose] public section

open Set MeasureTheory
open scoped ContDiff

namespace NavierStokes.Domain

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

private theorem young_line {r a b m z : ℝ} (hz : 0 ≤ z) (hm : m ≤ a + 2*r*b) :
    (2*z) * m ≤ z^2 + (2 + 8*r^2) * (a^2 + b^2) := by
  have h := mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ 2*z)
  linarith only [h, sq_nonneg (z - (a + 2*r*b)), sq_nonneg (a-2*r*b),
    sq_nonneg b, sq_nonneg (r*a)]

theorem trace_line {u v : ℝ → E} {b : ℝ → ℝ} {r : ℝ} (hr : 0 < r)
    (hu : ContinuousOn u (Icc 0 r)) (hv : ContinuousOn v (Icc 0 r))
    (hb : ContinuousOn b (Icc 0 r)) (hd : ∀ t ∈ Icc 0 r, HasDerivAt u (v t) t)
    (hle : ∀ t ∈ Icc 0 r, ‖v t‖ ≤ 2 * b t) :
    ‖u 0‖^2 ≤ ((2 + 8*r^2)/r) * ∫ t in Ioc 0 r, (‖u t‖^2 + (b t)^2) := by
  let G := fun t => (r-t) • v t + (-1 : ℝ) • u t
  let H := fun t => ‖u t‖^2 + (b t)^2
  let A := ‖u 0‖
  have hA : 0 ≤ A := norm_nonneg _
  have hc : ContinuousOn G (Icc 0 r) :=
    ((continuousOn_const.sub continuousOn_id).smul hv).add (continuousOn_const.smul hu)
  have hint : IntegrableOn G (Ioc 0 r) := hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hH : IntegrableOn H (Ioc 0 r) :=
    ((hu.norm.pow 2).add (hb.pow 2)).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hFTC : (∫ t in (0:ℝ)..r, G t) = (r-r) • u r - (r-0) • u 0 := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => (r-t) • u t)
    · rw [uIcc_of_le hr.le]
      intro t ht
      exact ((hasDerivAt_id' t).const_sub r).smul (hd t ht)
    · exact (intervalIntegrable_iff_integrableOn_Icc_of_le hr.le).mpr hc.integrableOn_Icc
  rw [intervalIntegral.integral_of_le hr.le] at hFTC
  have hbase : r*A ≤ ∫ t in Ioc 0 r, ‖G t‖ := by
    have hh := norm_integral_le_integral_norm (μ := volume.restrict (Ioc 0 r)) G
    rw [hFTC, sub_self, zero_smul, zero_sub, norm_neg, sub_zero, norm_smul,
      Real.norm_of_nonneg hr.le] at hh
    exact hh
  have hpt (t : ℝ) (ht : t ∈ Ioc 0 r) :
      2*A * ‖G t‖ ≤ A^2 + (2+8*r^2)*H t := by
    apply young_line hA
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht.2), neg_one_smul, norm_neg]
    have q := mul_le_mul_of_nonneg_left (hle t (Ioc_subset_Icc_self ht)) hr.le
    linarith only [q, mul_nonneg ht.1.le (norm_nonneg (v t))]
  have hcst : IntegrableOn (fun _ => A^2) (Ioc 0 r) := integrable_const _
  have hi := integral_mono_ae (hint.norm.const_mul (2*A))
    (hcst.add (hH.const_mul (2+8*r^2)))
    (ae_restrict_of_forall_mem measurableSet_Ioc hpt)
  simp only [Pi.add_apply] at hi
  rw [integral_const_mul, integral_add hcst (hH.const_mul _),
    integral_const_mul, setIntegral_const, Real.volume_real_Ioc_of_le hr.le, sub_zero,
    smul_eq_mul] at hi
  change A^2 ≤ _ * ∫ t in Ioc 0 r, H t
  rw [div_mul_eq_mul_div, le_div_iff₀ hr]
  linarith only [hi, mul_le_mul_of_nonneg_left hbase (by positivity : 0 ≤ 2*A)]

variable {d : ℕ} {D : Domain d} {f : Point d → E}

/-- Inhomogeneous energy density, using the operator norm of the derivative. -/
noncomputable def traceEnergy (f : Point d → E) (x : Point d) : ℝ :=
  ‖f x‖^2 + ‖fderiv ℝ f x‖^2

omit [CompleteSpace E] in
theorem traceEnergy_nonneg (f : Point d → E) (x : Point d) : 0 ≤ traceEnergy f x :=
  add_nonneg (sq_nonneg _) (sq_nonneg _)

omit [CompleteSpace E] in
theorem traceEnergy_cont (hf : ContDiff ℝ ∞ f) : Continuous (traceEnergy f) :=
  (hf.continuous.norm.pow 2).add ((hf.continuous_fderiv (by simp)).norm.pow 2)

omit [CompleteSpace E] in
theorem traceEnergy_integrable (D : Domain d) (hf : ContDiff ℝ ∞ f) :
    Integrable (traceEnergy f) D.bulk :=
  ((traceEnergy_cont hf).continuousOn.integrableOn_compact D.compact_closure).mono_set subset_closure

theorem WallBox.line (B : D.WallBox) (hf : ContDiff ℝ ∞ f) {w : B.tangent}
    (hw : w ∈ B.diskSet) :
    ‖f (B.base w)‖^2 ≤ ((2 + 8*B.r^2)/B.r) *
      ∫ t in Ioc 0 B.r, traceEnergy f (B.lift (w,t)) := by
  let T := fun t : ℝ => w.val + (-t) • D.normal B.x
  let g := B.chart.e.symm
  let v := fun t => fderiv ℝ g (T t) (-(D.normal B.x))
  let u := fun t => B.lift (w,t)
  have hm : MapsTo T (Icc 0 B.r) B.chart.e.target := fun _ ht => (B.slab_slice hw ht).1
  have hT : Continuous T := continuous_const.add (continuous_id.neg.smul continuous_const)
  have hu : ContinuousOn u (Icc 0 B.r) :=
    B.chart.e.continuousOn_invFun.comp hT.continuousOn hm
  have hv : ContinuousOn v (Icc 0 B.r) :=
    ((B.chart.smooth_inv.continuousOn_fderiv_of_isOpen B.chart.e.open_target
      (by simp)).comp hT.continuousOn hm).clm_apply continuousOn_const
  have hd (t) (ht : t ∈ Icc 0 B.r) : HasDerivAt u (v t) t := by
    have hT' : HasDerivAt T (-(D.normal B.x)) t := by
      simpa only [neg_one_smul] using! ((hasDerivAt_id' t).neg.smul_const (D.normal B.x)).const_add w.val
    have hg := B.chart.smooth_inv.contDiffAt (B.chart.e.open_target.mem_nhds (hm ht))
    exact (hg.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t hT'
  have hfv := (hf.continuous_fderiv (by simp)).comp_continuousOn hu
  rw [← B.lift_zero]
  refine trace_line (u := f ∘ u) (v := fun t => fderiv ℝ f (u t) (v t))
    (b := fun t => ‖fderiv ℝ f (u t)‖) B.positive (hf.continuous.comp_continuousOn hu)
    (hfv.clm_apply hv) hfv.norm ?_ ?_
  · intro t ht
    exact (hf.differentiable (by simp) (u t)).hasFDerivAt.comp_hasDerivAt t (hd t ht)
  · intro t ht
    have hnorm : ‖fderiv ℝ g (T t)‖ ≤ 2 := by
      simpa using norm_fderiv_le_of_lipschitzOn ℝ
        (B.chart.e.open_target.mem_nhds (hm ht)) B.chart.lip_inv
    have hvel : ‖v t‖ ≤ 2 := by
      apply ((fderiv ℝ g (T t)).le_opNorm _).trans
      rwa [norm_neg, D.normal_unit B.onWall, mul_one]
    apply ((fderiv ℝ f (u t)).le_opNorm _).trans
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right hvel (norm_nonneg _)

end NavierStokes.Domain
