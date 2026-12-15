module

public import NavierStokes.Spaces.TangentMap
public import NavierStokes.Spaces.TraceUnique
public import NavierStokes.Pressure.Parametric
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Square estimates for integrals over variable-radius balls
-/

@[expose] public section

open Set Metric MeasureTheory Filter NavierStokes.Pressure
open scoped RealInnerProductSpace ContDiff

namespace NavierStokes.Domain.TangentRadius

noncomputable section

variable {d : ℕ} {D : Domain d} (R : D.TangentRadius)

def ballSet (d : ℕ) := closedBall (0 : Point d) 1

theorem ballCompact : IsCompact (ballSet d) := isCompact_closedBall _ _

def vol (d : ℕ) := volume.real (ballSet d)

theorem vol_pos : 0 < vol d :=
  ENNReal.toReal_pos (measure_closedBall_pos _ _ one_pos).ne' measure_closedBall_lt_top.ne

theorem ball_sq {g : Point d → ℝ} (hg : Continuous g) :
    (∫ y in ballSet d, g y)^2 ≤ vol d * ∫ y in ballSet d, (g y)^2 := by
  let a := ∫ y in ballSet d, g y
  let M := vol d
  have hM : 0 < M := vol_pos
  have hi : IntegrableOn g (ballSet d) := hg.continuousOn.integrableOn_compact ballCompact
  have hi' : IntegrableOn (fun y => (g y)^2) (ballSet d) :=
    (hg.pow 2).continuousOn.integrableOn_compact ballCompact
  have : IsFiniteMeasure (volume.restrict (ballSet d)) :=
    isFiniteMeasure_restrict.mpr ballCompact.measure_lt_top.ne
  have h : 2*M*a*a ≤ ∫ y in ballSet d, M^2 * (g y)^2 + a^2 := by
    change 2*M*a*(∫ y in ballSet d, g y) ≤ _
    rw [← integral_const_mul]
    apply integral_mono (hi.const_mul _) ((hi'.const_mul _).add (integrable_const _))
    intro y
    simp only [Pi.add_apply]
    linarith only [sq_nonneg (M*g y - a)]
  rw [integral_add (hi'.const_mul _) (integrable_const _),integral_const_mul,
    setIntegral_const,smul_eq_mul] at h
  change 2*M*a*a ≤ M^2 * _ + M * a^2 at h
  change a^2 ≤ M * _
  apply le_of_mul_le_mul_left _ hM
  linarith only [h]

theorem energy_phi {f : Point d → ℝ} (hf : ContDiff ℝ ∞ f) {y : Point d} (hy : y ∈ ballSet d) :
    (∫ x, traceEnergy f (R.phi y x) ∂D.bulk) ≤ (2:ℝ)^d * ∫ x, traceEnergy f x ∂D.bulk := by
  rw [ballSet,mem_closedBall,dist_zero_right] at hy
  rw [← integral_map (R.smooth_phi y).continuous.aemeasurable
    (traceEnergy_cont hf).aestronglyMeasurable]
  apply (integral_mono_measure (R.map_le hy) (Eventually.of_forall (traceEnergy_nonneg f))
    ((D.traceEnergy_integrable hf).smul_measure (by simp))).trans
  simp [integral_smul_measure]

theorem average_sq {f : Point d → ℝ} {z : D.Jet ℝ} (hf : D.Represents z f)
    {g : Point d → Point d → ℝ} (hg : ContDiff ℝ ∞ g.uncurry)
    {C : ℝ} (hC : 0 ≤ C) (h : ∀ x ∈ D.carrier, ∀ y ∈ ballSet d,
      ‖g x y‖^2 ≤ C * traceEnergy f (R.phi y x)) :
    (∫ x, ‖∫ y in ballSet d, g x y‖^2 ∂D.bulk) ≤
      (vol d * C * vol d * (2:ℝ)^d) * ‖z‖^2 := by
  let E (x y : Point d) := traceEnergy f (R.phi y x)
  have hE : Continuous E.uncurry := (traceEnergy_cont hf.1).comp R.continuous_phi
  have hi : Integrable E.uncurry (D.bulk.prod (volume.restrict (ballSet d))) := by
    rw [bulk, Measure.prod_restrict]
    exact (hE.continuousOn.integrableOn_compact (D.compact_closure.prod ballCompact)).mono_set
      (Set.prod_mono subset_closure Subset.rfl)
  have hc : Continuous (fun x => ∫ y in ballSet d, g x y) :=
    (ContDiff.parametric_integral (f := g) ballCompact (Subset.refl _)
      ballCompact.measure_lt_top.ne hg).continuous
  have hL : Integrable (fun x => ‖∫ y in ballSet d, g x y‖^2) D.bulk :=
    ((hc.norm.pow 2).continuousOn.integrableOn_compact D.compact_closure).mono_set subset_closure
  have h1 : (∫ x, ‖∫ y in ballSet d, g x y‖^2 ∂D.bulk) ≤
      (vol d*C) * ∫ x, (∫ y in ballSet d, E x y) ∂D.bulk := by
    rw [← integral_const_mul]
    apply integral_mono_ae hL (hi.integral_prod_left.const_mul _)
    filter_upwards [ae_restrict_mem D.isOpen.measurableSet] with x hx
    have hc' : Continuous (g x) := hg.continuous.comp (continuous_const.prodMk continuous_id)
    have hE' : Continuous (E x) := hE.comp (continuous_const.prodMk continuous_id)
    rw [Real.norm_eq_abs,sq_abs,mul_assoc,← integral_const_mul]
    apply (ball_sq hc').trans
    apply mul_le_mul_of_nonneg_left _ vol_pos.le
    apply setIntegral_mono_on ((hc'.pow 2).continuousOn.integrableOn_compact ballCompact)
      ((continuous_const.mul hE').continuousOn.integrableOn_compact ballCompact)
      ballCompact.measurableSet
    intro y hy
    simpa only [E, Pi.pow_apply,Pi.mul_apply,Real.norm_eq_abs,sq_abs] using h x hx y hy
  rw [integral_integral_swap hi] at h1
  apply h1.trans
  rw [mul_assoc (vol d * C * vol d),mul_assoc (vol d * C)]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg vol_pos.le hC)
  change _ ≤ volume.real (ballSet d) * _
  rw [← smul_eq_mul,← setIntegral_const]
  apply setIntegral_mono_on hi.integral_prod_right
    (integrableOn_const ballCompact.measure_lt_top.ne) ballCompact.measurableSet
  intro y hy
  exact (R.energy_phi hf.1 hy).trans (mul_le_mul_of_nonneg_left hf.energy_le (by positivity))

end
end NavierStokes.Domain.TangentRadius
