module

public import NavierStokes.Equations.Weak
public import NavierStokes.Spaces.TraceUnique
public import Mathlib.MeasureTheory.Function.Holder
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Convective products paired with a bounded continuous function

At a fixed time the two velocities are actual L² classes. The estimate
is uniform in time and uses only the supremum norm of the multiplier.
-/

@[expose] public section

namespace NavierStokes

noncomputable section

open MeasureTheory Set Filter
open scoped BoundedContinuousFunction ENNReal Topology

variable {d : ℕ}

instance Domain.bulk_finite (D : Domain d) : IsFiniteMeasure D.bulk :=
  isFiniteMeasure_restrict.mpr
    ((measure_mono subset_closure).trans_lt D.compact_closure.measure_lt_top).ne

namespace Pressure

variable {D : Domain d}

theorem norm_product_integral_le {X E : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup E] (u v : Lp E 2 μ) :
    (∫ x, ‖u x‖ * ‖v x‖ ∂μ) ≤ ‖u‖ * ‖v‖ := by
  have hm (w : Lp E 2 μ) : MemLp (fun x => ‖w x‖) (ENNReal.ofReal 2) μ := by
    simpa using (Lp.memLp w).norm
  have hs (w : Lp E 2 μ) : (∫ x, ‖w x‖ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) = ‖w‖ := by
    simp only [Real.rpow_two, ← Domain.l2_norm_sq, ← Real.sqrt_eq_rpow, Real.sqrt_sq (norm_nonneg _)]
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (ae_of_all _ (fun x => norm_nonneg (u x))) (ae_of_all _ (fun x => norm_nonneg (v x))) (hm u) (hm v)
  rwa [hs, hs] at h

variable (i j : Fin d) (B : SpaceTime d →ᵇ ℝ) (t : ℝ) (u v : D.Velocity)

def convPair (i j : Fin d) (B : SpaceTime d →ᵇ ℝ) (t : ℝ) (u v : D.Velocity) :=
  ∫ x, u x i * v x j * B (t,x) ∂D.bulk

theorem conv_bound (x : Point d) :
    ‖u x i * v x j * B (t,x)‖ ≤ ‖u x‖ * ‖v x‖ * ‖B‖ := by
  rw [norm_mul, norm_mul]
  exact mul_le_mul (mul_le_mul (PiLp.norm_apply_le _ _) (PiLp.norm_apply_le _ _)
    (norm_nonneg _) (norm_nonneg _)) (B.norm_coe_le_norm _) (norm_nonneg _) (by positivity)

theorem conv_measurable :
    AEStronglyMeasurable (fun x => u x i * v x j * B (t,x)) D.bulk := by
  have h (w : D.Velocity) (k : Fin d) : AEStronglyMeasurable (fun x => w x k) D.bulk :=
    (EuclideanSpace.proj k : Point d →L[ℝ] ℝ).continuous.comp_aestronglyMeasurable
      (Lp.aestronglyMeasurable _)
  exact ((h u i).mul (h v j)).mul
    (B.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable

theorem conv_majorant_integrable :
    Integrable (fun x => ‖u x‖ * ‖v x‖ * ‖B‖) D.bulk :=
  ((Lp.memLp u).norm.integrable_mul (Lp.memLp v).norm).mul_const _

theorem conv_integrable :
    Integrable (fun x => u x i * v x j * B (t,x)) D.bulk :=
  (conv_majorant_integrable B u v).mono' (conv_measurable i j B t u v)
    (ae_of_all _ (conv_bound i j B t u v))

theorem convPair_bound : ‖convPair i j B t u v‖ ≤ ‖u‖ * ‖v‖ * ‖B‖ := by
  refine (norm_integral_le_integral_norm _).trans
    ((integral_mono (conv_integrable i j B t u v).norm (conv_majorant_integrable B u v)
      (conv_bound i j B t u v)).trans ?_)
  rw [integral_mul_const]
  exact mul_le_mul_of_nonneg_right (norm_product_integral_le u v) (norm_nonneg _)

theorem convPair_time : Continuous (fun t => convPair i j B t u v) := by
  exact continuous_of_dominated
    (fun t => conv_measurable i j B t u v)
    (fun t => ae_of_all _ (conv_bound i j B t u v)) (conv_majorant_integrable B u v)
    (ae_of_all _ fun _ => continuous_const.mul
      (B.continuous.comp (continuous_id.prodMk continuous_const)))

theorem convPair_lipschitz (u' v' : D.Velocity) :
    ‖convPair i j B t u v - convPair i j B t u' v'‖ ≤
      ‖u-u'‖ * ‖v‖ * ‖B‖ + ‖u'‖ * ‖v-v'‖ * ‖B‖ := by
  have he : convPair i j B t u v - convPair i j B t u' v' =
      convPair i j B t (u-u') v + convPair i j B t u' (v-v') := by
    unfold convPair
    rw [← integral_sub (conv_integrable i j B t u v) (conv_integrable i j B t u' v'),
      ← integral_add (conv_integrable i j B t (u-u') v) (conv_integrable i j B t u' (v-v'))]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub u u', Lp.coeFn_sub v v'] with x hu hv
    simp only [hu, hv, Pi.sub_apply, PiLp.sub_apply]
    ring
  rw [he]
  exact (norm_add_le _ _).trans (add_le_add (convPair_bound _ _ _ _ _ _) (convPair_bound _ _ _ _ _ _))

end Pressure
end
end NavierStokes
