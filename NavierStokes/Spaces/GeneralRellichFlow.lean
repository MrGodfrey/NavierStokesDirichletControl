module

public import NavierStokes.Spaces.InwardFlow
public import NavierStokes.Spaces.TraceUnique
import Mathlib.Analysis.InnerProductSpace.NormDet
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Moving the norm into the fluid interior

An inward deformation with Jacobian bounded below compares the bulk norm
to the norm on a compact subset, up to an arbitrarily small multiple of
the full Sobolev energy. The estimate is uniform on the graph unit ball.
-/

@[expose] public section

namespace NavierStokes.Domain.InwardFlow
noncomputable section

open Set MeasureTheory Filter Metric
open scoped Topology ContDiff RealInnerProductSpace

variable {d : ℕ} {D : Domain d} (F : D.InwardFlow)

theorem eventually_jacobian : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ x ∈ closure D.carrier,
    1/2 ≤ |(fderiv ℝ (F.phi t) x).det| := by
  have hc : Continuous (fun z : ℝ × Point d => |(fderiv ℝ (F.phi z.1) z.2).det|) := by
    simp_rw [F.phi_fderiv]
    exact (ContinuousLinearMap.continuous_det.comp (continuous_const.add
      (continuous_fst.smul ((F.smooth.continuous_fderiv (by simp)).comp continuous_snd)))).abs
  apply Eventually.filter_mono nhdsWithin_le_nhds
  apply D.compact_closure.eventually_forall_of_forall_eventually
    (P := fun t x => 1/2 ≤ |(fderiv ℝ (F.phi t) x).det|)
  intro x _
  have h : (1:ℝ)/2 < |(fderiv ℝ (F.phi 0) x).det| := by
    rw [show F.phi 0 = id from funext F.phi_zero, fderiv_id]
    change (1 : ℝ)/2 < |LinearMap.det (LinearMap.id : Point d →ₗ[ℝ] Point d)|
    rw [LinearMap.det_id]
    norm_num
  exact ((hc.tendsto (0,x)).eventually (lt_mem_nhds h)).mono fun _ he => le_of_lt he

def Good (t : ℝ) : Prop :=
  MapsTo (F.phi t) (closure D.carrier) D.carrier ∧ Function.Injective (F.phi t) ∧
    ∀ x ∈ closure D.carrier, 1/2 ≤ |(fderiv ℝ (F.phi t) x).det|

theorem eventually_good : ∀ᶠ t in 𝓝[>] (0 : ℝ), F.Good t := by
  filter_upwards [F.eventually_mapsTo,F.eventually_antilipschitz,F.eventually_jacobian]
    with t ht hi hj
  exact ⟨ht,hi.injective,hj⟩

theorem integral_pull_le {t : ℝ} (ht : F.Good t) {g : Point d → ℝ}
    (hg : Continuous g) (hn : ∀ x, 0 ≤ g x) :
    (∫ x, g (F.phi t x) ∂D.bulk) ≤ 2 * ∫ x, g x ∂D.bulk := by
  have hm : F.phi t '' D.carrier ⊆ D.carrier := fun _ ⟨x,hx,e⟩ =>
    e ▸ ht.1 (subset_closure hx)
  have hd (x) (_ : x ∈ D.carrier) :
      HasFDerivWithinAt (F.phi t) (fderiv ℝ (F.phi t) x) D.carrier x :=
    ((F.phi_smooth t).differentiable (by simp) x).hasFDerivAt.hasFDerivWithinAt
  have hi := hg.continuousOn.integrableOn_compact (μ := volume) D.compact_closure
  have h₁ : Integrable (fun x => g (F.phi t x)) D.bulk :=
    ((hg.comp (F.phi_smooth t).continuous).continuousOn.integrableOn_compact
      D.compact_closure).mono_set subset_closure
  have h₂ := (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume
    D.isOpen.measurableSet hd ht.2.1.injOn g).mp (hi.mono_set (hm.trans subset_closure))
  have h₃ := setIntegral_mono_set (hi.mono_set (show D.carrier ⊆ closure D.carrier from
    subset_closure)) (ae_of_all _ hn) (Eventually.of_forall hm)
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume D.isOpen.measurableSet
    hd ht.2.1.injOn] at h₃
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h₃ (by norm_num : (0:ℝ) ≤ 2))
  rw [← integral_const_mul]
  refine setIntegral_mono_on h₁ (h₂.const_mul 2) D.isOpen.measurableSet ?_
  intro x hx
  rw [smul_eq_mul, ← mul_assoc]
  exact le_mul_of_one_le_left (hn _) (by linarith only [ht.2.2 x (subset_closure hx)])

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : Point d → E} {C δ : ℝ}

theorem line_norm_le (hf : ContDiff ℝ ∞ f) (hC : ∀ x, ‖F.W x‖ ≤ C)
    (hδ : 0 ≤ δ) (x : Point d) :
    ‖f x‖^2 ≤ ‖f (F.phi δ x)‖^2 + C * (∫ t in Ioc (0:ℝ) δ, traceEnergy f (F.phi t x)) := by
  let u := fun t => f (F.phi t x)
  let v := fun t => fderiv ℝ f (F.phi t x) (F.W x)
  let G := fun t => 2 * ⟪u t, v t⟫
  have hp : Continuous (fun t => F.phi t x) :=
    F.phi_continuous.comp (continuous_id.prodMk continuous_const)
  have hc : Continuous G := continuous_const.mul ((hf.continuous.comp hp).inner
    (((hf.continuous_fderiv (by simp)).comp hp).clm_apply continuous_const))
  have hd (t : ℝ) : HasDerivAt u (v t) t := by
    have h := ((hasDerivAt_id' t).smul_const (F.W x)).const_add x
    rw [one_smul] at h
    exact (hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t h
  have he : (∫ t in (0:ℝ)..δ, G t) = ‖u δ‖^2 - ‖u 0‖^2 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => ‖u t‖^2)
      (fun t _ => (hd t).norm_sq) (hc.intervalIntegrable _ _)
  rw [intervalIntegral.integral_of_le hδ, show u 0 = f x by simp [u]] at he
  have hlo (t : ℝ) : -G t ≤ C * traceEnergy f (F.phi t x) := by
    have h₁ : ‖v t‖ ≤ ‖fderiv ℝ f (F.phi t x)‖ * C :=
      ((fderiv ℝ f (F.phi t x)).le_opNorm _).trans
        (mul_le_mul_of_nonneg_left (hC x) (norm_nonneg _))
    have h₂ := (neg_le_abs ⟪u t,v t⟫).trans ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left h₁ (norm_nonneg _)))
    change -(2 * ⟪u t,v t⟫) ≤ C * (‖u t‖ ^ 2 + ‖fderiv ℝ f (F.phi t x)‖ ^ 2)
    linarith only [h₂, mul_nonneg ((norm_nonneg _).trans (hC x))
      (sq_nonneg (‖u t‖ - ‖fderiv ℝ f (F.phi t x)‖))]
  have hi : IntegrableOn G (Ioc 0 δ) := hc.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hj : IntegrableOn (fun t => traceEnergy f (F.phi t x)) (Ioc 0 δ) :=
    ((traceEnergy_cont hf).comp hp).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hb := integral_mono hi.neg (hj.const_mul C) hlo
  simp only [Pi.neg_apply] at hb
  rw [integral_neg, he, integral_const_mul] at hb
  change ‖f x‖ ^ 2 ≤ ‖u δ‖ ^ 2 + _
  linarith only [hb]

end
end NavierStokes.Domain.InwardFlow
