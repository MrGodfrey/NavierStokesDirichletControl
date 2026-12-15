module

public import NavierStokes.Pressure.Parametric
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Smooth families in the supremum norm on compact sets
-/

@[expose] public section

namespace NavierStokes.Potential

noncomputable section

open Set Metric Filter
open scoped ContDiff Topology

variable {P E V : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V]
  {K : Set E} [CompactSpace K] {f : P → E → V}

def slice (K : Set E) (hf : ContDiff ℝ ∞ f.uncurry) (p : P) : C(K,V) :=
  ⟨fun x => f p x, hf.continuous.comp (continuous_const.prodMk continuous_subtype_val)⟩

omit [CompactSpace K] in
theorem slice_continuous (hf : ContDiff ℝ ∞ f.uncurry) : Continuous (slice K hf) :=
  ContinuousMap.continuous_of_continuous_uncurry _ (hf.continuous.comp
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)))

def applyFamily : C(K,P →L[ℝ] V) →L[ℝ] P →L[ℝ] C(K,V) := by
  let A (F : C(K,P →L[ℝ] V)) : P →ₗ[ℝ] C(K,V) :=
    { toFun := fun v => ⟨fun x => F x v, F.continuous.clm_apply continuous_const⟩
      map_add' := fun v w => ContinuousMap.ext fun x => (F x).map_add v w
      map_smul' := fun c v => ContinuousMap.ext fun x => (F x).map_smul c v }
  have h (F : C(K,P →L[ℝ] V)) (v : P) : ‖A F v‖ ≤ ‖F‖ * ‖v‖ := by
    apply ((A F v).norm_le (mul_nonneg (norm_nonneg F) (norm_nonneg v))).mpr
    exact fun x => ((F x).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (F.norm_coe_le_norm x) (norm_nonneg _))
  let L : C(K,P →L[ℝ] V) →ₗ[ℝ] P →L[ℝ] C(K,V) :=
    { toFun := fun F => (A F).mkContinuous ‖F‖ (h F)
      map_add' := fun F G => by ext; rfl
      map_smul' := fun c F => by ext; rfl }
  refine LinearMap.mkContinuous (E := C(K,P →L[ℝ] V)) (F := P →L[ℝ] C(K,V)) (σ := RingHom.id ℝ) L 1 ?_
  intro F

  rw [one_mul]
  exact (L F).opNorm_le_bound (norm_nonneg F) (h F)

def parameterDiff (f : P → E → V) (p : P) (x : E) := fderiv ℝ (fun q => f q x) p

theorem partial_smooth (hf : ContDiff ℝ ∞ f.uncurry) :
    ContDiff ℝ ∞ (parameterDiff f).uncurry := Pressure.param_deriv_smooth hf

theorem slice_derivative (hf : ContDiff ℝ ∞ f.uncurry) (p : P) :
    HasFDerivAt (slice K hf) (applyFamily (slice K (partial_smooth hf) p)) p := by
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  have hd := slice_continuous (K := K) (partial_smooth hf)
  obtain ⟨δ,hδ,hu⟩ := Metric.continuousAt_iff.mp (hd.continuousAt (x := p)) ε hε
  filter_upwards [ball_mem_nhds p hδ] with q hq
  apply (ContinuousMap.norm_le _ (mul_nonneg hε.le (norm_nonneg _))).mpr
  intro x
  have h : ContDiff ℝ ∞ (fun q => f q x) := hf.comp (contDiff_id.prodMk contDiff_const)
  change ‖f q x - f p x - parameterDiff f p x (q - p)‖ ≤ ε * ‖q - p‖
  refine (convex_ball p δ).norm_image_sub_le_of_norm_fderiv_le' (φ := parameterDiff f p x)
    (fun q _ => h.differentiable (by simp) q) ?_ (mem_ball_self hδ) hq
  intro z hz
  have hb := (hu hz).le
  rw [dist_eq_norm] at hb
  exact ((slice K (partial_smooth hf) z - slice K (partial_smooth hf) p).norm_coe_le_norm x).trans hb

theorem slice_smooth (hf : ContDiff ℝ ∞ f.uncurry) :
    ContDiff ℝ ∞ (slice K hf) := by
  rw [contDiff_infty]
  intro n
  induction n generalizing V with
  | zero => exact contDiff_zero.mpr (slice_continuous hf)
  | succ n ih =>
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv]
    refine ⟨fun p => (slice_derivative hf p).differentiableAt,by simp,?_⟩
    have he : fderiv ℝ (slice K hf) = applyFamily ∘ slice K (partial_smooth hf) :=
      funext fun p => (slice_derivative hf p).fderiv
    rw [he]
    exact applyFamily.contDiff.comp (ih (partial_smooth hf))

end
end NavierStokes.Potential
