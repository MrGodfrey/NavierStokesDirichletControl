module

public import NavierStokes.Examples.DomainAudit
public import NavierStokes.Energy.PhysicalInitial
public import NavierStokes.Equations.RegularTimes
public import NavierStokes.Equations.Rest
import Mathlib.Tactic.Linarith

/-!
# The class of prescribed free trajectories

Compare the pressure formulation with a test against solenoidal fields
and an energy inequality only at almost every later time. In this latter
description neither strong continuity at the initial time nor a uniform
bound is an assumption. Weak continuity fixes all values, including the
two endpoints. This file is downstream of the main proofs.
-/

@[expose] public section

open Set MeasureTheory
open scoped RealInnerProductSpace

namespace NavierStokes.Review

variable {d : ℕ} {D : Domain d} {u : D.Path} {g : ℝ → D.Derivs (Point d)}
  {a b s : ℝ}

/-- Energy inequality only for almost every later time, without work. -/
def EnergyAE (u : D.Path) (g : ℝ → D.Derivs (Point d)) (s b : ℝ) : Prop :=
  ∀ᵐ t ∂timeMeasure s b, ‖u t‖^2 + 2 * (∫ r in Ioc s t, ‖g r‖^2) ≤ ‖u s‖^2

/-- Zero forcing, no pressure variable, and the energy inequality from
the initial time and almost every other starting time. -/
structure FreeTests (u : D.Path) (a b : ℝ) : Prop where
  weak : D.WeakOn u a b
  dirichlet : ∀ᵐ t ∂timeMeasure a b, u t ∈ D.V
  balance : ∀ X : Fin d → D.Test a b, Pressure.divTest X = 0 →
    (∑ i, ∫ t, ∫ x, Domain.tested u 0 i (X i) t x ∂D.bulk ∂timeMeasure a b) = 0
  energy : ∃ g : ℝ → D.Derivs (Point d), D.TimeH1 u g a b ∧
    EnergyAE u g a b ∧ ∀ᵐ s ∂timeMeasure a b, EnergyAE u g s b

/-- The affine lower bound at the chosen endpoint is weakly continuous. -/
theorem energy_of_ae (hu : D.WeakOn u a b) (hg : D.TimeH1 u g a b)
    (has : a ≤ s) (hsb : s < b) (he : EnergyAE u g s b) :
    D.EnergyFrom u g 0 s b := by
  have hm : timeMeasure s b = volume.restrict (Icc s b) :=
    Measure.restrict_congr_set Ioo_ae_eq_Icc
  have hi := hg.2.1.norm.integrable_sq.mono_measure
    (show timeMeasure s b ≤ timeMeasure a b from
      Measure.restrict_mono_set _ (Ioo_subset_Ioo_left has))
  unfold EnergyAE at he
  rw [hm] at hi he
  intro t ht
  let A := fun r => 2 * ⟪u r, u t⟫ - ‖u t‖^2 + 2 * (∫ q in Ioc s r, ‖g q‖^2)
  have hc : ContinuousOn A (Icc s b) :=
    ((continuousOn_const.mul ((hu (u t)).mono (Icc_subset_Icc_left has))).sub
      continuousOn_const).add (continuousOn_const.mul (intervalIntegral.continuousOn_primitive hi))
  have h : (fun r => min (A r) (‖u s‖^2)) =ᵐ[volume.restrict (Icc s b)] A := by
    filter_upwards [he] with r hr
    apply min_eq_left
    unfold A
    linarith only [hr, norm_sub_sq_real (u r) (u t), sq_nonneg ‖u r - u t‖]
  have hm' : min (A t) (‖u s‖^2) = A t :=
    Measure.eqOn_Icc_of_ae_eq volume hsb.ne h (hc.inf continuousOn_const) hc ht
  have hle := min_eq_left_iff.mp hm'
  simpa only [A,real_inner_self_eq_norm_sq,two_mul,add_sub_cancel_right,D.power_zero,
    Pi.zero_apply,integral_zero,add_zero] using hle

theorem ae_of_energy (he : D.EnergyFrom u g 0 s b) : EnergyAE u g s b := by
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  simpa only [D.power_zero,Pi.zero_apply,integral_zero,mul_zero,add_zero] using
    he t (Ioo_subset_Icc_self ht)

/-- No restriction to a special representative or continuation of a
three-dimensional free solution is needed. -/
theorem free_iff_tests (hab : a < b) : D.Free u a b ↔ FreeTests u a b := by
  have hm (hu : MemLp u 2 (timeMeasure a b)) :
      (∃ p : D.Pressure a b, Domain.Momentum u 0 p) ↔
      ∀ X : Fin d → D.Test a b, Pressure.divTest X = 0 →
        (∑ i, ∫ t, ∫ x, Domain.tested u 0 i (X i) t x ∂D.bulk ∂timeMeasure a b) = 0 := by
    rw [testPressure D (f := (0 : Force d)) hu continuous_const]
    unfold Pressure.SolenoidalTests
    have hf : Continuous (0 : Force d) := continuous_const
    have he (i : Fin d) (φ : D.Test a b) := Pressure.residual_apply i hu hf φ
    simp only [he]
  constructor
  · intro h
    obtain ⟨g,hg,h₀,hl⟩ := h.energy
    exact ⟨h.weak,h.dirichlet,(hm hg.1).mp h.momentum,g,hg,ae_of_energy h₀,
      hl.mono fun _ hs => ae_of_energy hs⟩
  intro h
  obtain ⟨g,hg,h₀,hl⟩ := h.energy
  have he := energy_of_ae h.weak hg le_rfl hab h₀
  have hp : Integrable (D.power u 0) (timeMeasure a b) := by
    rw [D.power_zero]
    exact integrable_zero _ _ _
  refine ⟨rfl,he.strong_initial hab.le h.weak hp,h.weak,?_,?_,h.dirichlet,
    (hm hg.1).mpr h.balance,ae_of_all _ fun _ => by simp,hp,g,hg,he,?_⟩
  · intro t ht
    exact D.closure_V_subset_H (h.weak.mem_closure hab D.VSpace h.dirichlet ht)
  · refine MemLp.of_bound hg.1.aestronglyMeasurable ‖u a‖ ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have hsq := he.growth t (Ioo_subset_Icc_self ht)
    simp only [D.power_zero,Pi.zero_apply,integral_zero,mul_zero,add_zero] at hsq
    exact le_of_sq_le_sq hsq (norm_nonneg _)
  · filter_upwards [hl, ae_restrict_mem measurableSet_Ioo] with s hs ht
    exact energy_of_ae h.weak hg ht.1.le ht.2 hs

end NavierStokes.Review
