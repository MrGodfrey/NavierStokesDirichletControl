module

public import NavierStokes.Observability.Weights
public import NavierStokes.Spaces.Sobolev
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

/-!
# Weighted observations of a continuous L² path

Weights are allowed to be discontinuous at the endpoints. Continuity on
the open interval uses dominated convergence for a frozen state plus a
uniform estimate for the change of state in L². This avoids assuming a
jointly measurable choice of representatives.
-/

@[expose] public section

open Set MeasureTheory Filter
open scoped ContDiff Topology RealInnerProductSpace

noncomputable section

namespace NavierStokes.Observability

variable {d : ℕ} {D : Domain d} {W : Point d → ℝ} {C : ℝ}

/-- Weighted mass of an L² class, with all integrations on the domain. -/
def mass (D : Domain d) (W : Point d → ℝ) (v : D.Velocity) : ℝ :=
  ∫ x, W x * ‖v x‖ ^ 2 ∂D.bulk

theorem plain_mass (D : Domain d) (v : D.Velocity) :
    (∫ x, ‖v x‖ ^ 2 ∂D.bulk) = ‖v‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq v,L2.inner_def]
  exact integral_congr_ae (ae_of_all _ fun x => (real_inner_self_eq_norm_sq (v x)).symm)

theorem int_sq (D : Domain d) (v : D.Velocity) :
    Integrable (fun x => ‖v x‖ ^ 2) D.bulk :=
  (show MemLp v (↑(2:ℕ)) D.bulk from by simpa using Lp.memLp v).integrable_norm_pow (by decide)

private theorem weighted_ae (v : D.Velocity) (h : ∀ᵐ x ∂D.bulk, W x ∈ Icc 0 C) :
    ∀ᵐ x ∂D.bulk, ‖W x * ‖v x‖ ^ 2‖ ≤ C * ‖v x‖ ^ 2 := by
  filter_upwards [h] with x hx
  rw [Real.norm_of_nonneg (mul_nonneg hx.1 (sq_nonneg _))]
  exact mul_le_mul_of_nonneg_right hx.2 (sq_nonneg _)

theorem weighted_integrable (v : D.Velocity) (hm : AEStronglyMeasurable W D.bulk)
    (h : ∀ᵐ x ∂D.bulk, W x ∈ Icc 0 C) :
    Integrable (fun x => W x * ‖v x‖ ^ 2) D.bulk :=
  ((int_sq D v).const_mul C).mono' (hm.mul (int_sq D v).aestronglyMeasurable)
    (weighted_ae v h)

theorem norm_mass_le (v : D.Velocity) (h : ∀ᵐ x ∂D.bulk, W x ∈ Icc 0 C) :
    ‖mass D W v‖ ≤ C * ‖v‖ ^ 2 := by
  have h' := norm_integral_le_of_norm_le ((int_sq D v).const_mul C) (weighted_ae v h)
  rwa [integral_const_mul,plain_mass] at h'

private theorem weighted_field (v : D.Velocity) (hm : AEStronglyMeasurable W D.bulk)
    (hC : 0 ≤ C) (h : ∀ᵐ x ∂D.bulk, W x ∈ Icc 0 C) :
    ∃ z : D.Velocity, ‖z‖ ≤ C * ‖v‖ ∧ ∀ᵐ x ∂D.bulk, z x = W x • v x := by
  have hle : ∀ᵐ x ∂D.bulk, ‖W x • v x‖ ≤ ‖(C • v : D.Velocity) x‖ := by
    filter_upwards [h,Lp.coeFn_smul C v] with x hx he
    rw [he,Pi.smul_apply,norm_smul,norm_smul,Real.norm_of_nonneg hx.1,Real.norm_of_nonneg hC]
    exact mul_le_mul_of_nonneg_right hx.2 (norm_nonneg _)
  have hf := (Lp.memLp (C • v : D.Velocity)).mono (f := fun x => W x • v x)
    (hm.smul (Lp.memLp v).aestronglyMeasurable) hle
  refine ⟨hf.toLp _,?_,hf.coeFn_toLp⟩
  rw [← Real.norm_of_nonneg hC,← norm_smul]
  refine Lp.norm_le_norm_of_ae_le ?_
  filter_upwards [hf.coeFn_toLp,hle] with x hx hh
  rwa [hx]

theorem mass_sub_le (u v : D.Velocity) (hm : AEStronglyMeasurable W D.bulk)
    (hC : 0 ≤ C) (h : ∀ᵐ x ∂D.bulk, W x ∈ Icc 0 C) :
    ‖mass D W u - mass D W v‖ ≤ C * ‖u + v‖ * ‖u - v‖ := by
  obtain ⟨z,hz,he⟩ := weighted_field (u+v) hm hC h
  have hh : mass D W u - mass D W v = ⟪z,u-v⟫ := by
    rw [mass,mass,← integral_sub (weighted_integrable u hm h) (weighted_integrable v hm h),
      L2.inner_def]
    apply integral_congr_ae
    filter_upwards [he,Lp.coeFn_add u v,Lp.coeFn_sub u v] with x hx h₁ h₂
    rw [hx,h₁,h₂,Pi.add_apply,Pi.sub_apply,real_inner_smul_left,inner_add_left,
      inner_sub_right,inner_sub_right,real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq,real_inner_comm (v x)]
    ring
  rw [hh]
  exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hz (norm_nonneg _))

variable {l : ℝ} {K : ℝ → Point d → ℝ} {U : D.Path}

theorem mass_continuousOn (hU : ContinuousOn U (Icc 0 l)) (hC : 0 ≤ C)
    (hm : ∀ t ∈ Ioo 0 l, AEStronglyMeasurable (K t) D.bulk)
    (hb : ∀ t ∈ Ioo 0 l, ∀ᵐ x ∂D.bulk, K t x ∈ Icc 0 C)
    (hk : ∀ᵐ x ∂D.bulk, ContinuousOn (fun t => K t x) (Ioo 0 l)) :
    ContinuousOn (fun t => mass D (K t) (U t)) (Ioo 0 l) := by
  intro t ht
  have h₁ : Tendsto (fun r => mass D (K r) (U t)) (𝓝[Ioo 0 l] t)
      (𝓝 (mass D (K t) (U t))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun x => C * ‖U t x‖ ^ 2)
      ?_ ?_ ((int_sq D (U t)).const_mul C) ?_
    · filter_upwards [self_mem_nhdsWithin] with r hr
      exact (weighted_integrable (U t) (hm r hr) (hb r hr)).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with r hr using weighted_ae (U t) (hb r hr)
    · filter_upwards [hk] with x hx using (hx t ht).mul tendsto_const_nhds
  have hu : Tendsto U (𝓝[Ioo 0 l] t) (𝓝 (U t)) := hU.mono Ioo_subset_Icc_self t ht
  have h₂ : Tendsto (fun r => mass D (K r) (U r) - mass D (K r) (U t))
      (𝓝[Ioo 0 l] t) (𝓝 0) := by
    have hb' : Tendsto (fun r => C * ‖U r + U t‖ * ‖U r - U t‖)
        (𝓝[Ioo 0 l] t) (𝓝 0) := by
      simpa only [sub_self,norm_zero,mul_zero] using
        (tendsto_const_nhds (x := C) |>.mul (hu.add tendsto_const_nhds).norm).mul
          (hu.sub (tendsto_const_nhds (x := U t))).norm
    refine squeeze_zero_norm' ?_ hb'
    filter_upwards [self_mem_nhdsWithin] with r hr using
      mass_sub_le (U r) (U t) (hm r hr) hC (hb r hr)
  rw [ContinuousWithinAt]
  simpa only [sub_add_cancel,zero_add] using h₂.add h₁

theorem mass_integrableOn (hU : ContinuousOn U (Icc 0 l)) (hC : 0 ≤ C)
    (hm : ∀ t ∈ Ioo 0 l, AEStronglyMeasurable (K t) D.bulk)
    (hb : ∀ t ∈ Ioo 0 l, ∀ᵐ x ∂D.bulk, K t x ∈ Icc 0 C)
    (hk : ∀ᵐ x ∂D.bulk, ContinuousOn (fun t => K t x) (Ioo 0 l)) :
    IntegrableOn (fun t => mass D (K t) (U t)) (Ioc 0 l) := by
  rw [IntegrableOn, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  have hi : IntegrableOn (fun t => C * ‖U t‖ ^ 2) (Icc 0 l) :=
    (continuousOn_const.mul (hU.norm.pow 2)).integrableOn_Icc
  apply (hi.mono_set Ioo_subset_Icc_self).mono'
    ((mass_continuousOn hU hC hm hb hk).aestronglyMeasurable measurableSet_Ioo)
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht using norm_mass_le (U t) (hb t ht)

theorem observation_integrableOn (hU : ContinuousOn U (Icc 0 l))
    {B : Set (Point d)} (hB : MeasurableSet B) :
    IntegrableOn (fun t => ∫ x in B, ‖U t x‖ ^ 2 ∂D.bulk) (Ioc 0 l) := by
  let W := B.indicator (fun _ => (1 : ℝ))
  have hm : AEStronglyMeasurable W D.bulk :=
    aestronglyMeasurable_const.indicator hB
  have hb (x) : W x ∈ Icc 0 1 := by
    by_cases h : x ∈ B <;> simp [W,h]
  have he (t) : (∫ x in B, ‖U t x‖ ^ 2 ∂D.bulk) = mass D W (U t) := by
    rw [← integral_indicator hB,mass]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    by_cases h : x ∈ B <;> simp [W,h]
  simp_rw [he]
  exact mass_integrableOn (K := fun _ => W) hU zero_le_one (fun _ _ => hm)
    (fun _ _ => ae_of_all _ hb) (ae_of_all _ fun _ => continuousOn_const)

end NavierStokes.Observability
