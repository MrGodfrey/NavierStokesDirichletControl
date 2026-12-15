module

public import NavierStokes.Observability.HeatFlux
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# An integrated square estimate for each spatial slice

Retaining half of both squares leaves a quadratic penalty for the
multiplier h + Δa. The remaining flux has the correct sign for an
exponent with nonnegative outward derivative.
-/

@[expose] public section

open Set MeasureTheory Filter InnerProductSpace
open scoped ContDiff Topology RealInnerProductSpace

noncomputable section

namespace NavierStokes.Observability.Heat

variable {d : ℕ} {D : Domain d}

variable {u T a V h J : Point d → ℝ}

/-- Antisymmetric part of the conjugated forward heat operator. -/
def minus (u T a : Point d → ℝ) (x : Point d) :=
  T x - 2 * dot u a x - lap a x * u x

/-- Conjugated heat operator, when V = ∂ₜa − |∇a|². -/
def op (u T a V : Point d → ℝ) (x : Point d) := plus u V x + minus u T a x

/-- The lower bound on the square after the divergence and the total
time derivative have been extracted. -/
def gain (u T a V h J : Point d → ℝ) (x : Point d) :=
  bulk u a V h J x - 2 * (h x + lap a x)^2 * u x ^ 2 +
    ((plus u V x)^2 + (minus u T a x)^2) / 2

theorem op_smooth (hu : ContDiff ℝ ∞ u) (hT : ContDiff ℝ ∞ T)
    (ha : ContDiff ℝ ∞ a) (hV : ContDiff ℝ ∞ V) : ContDiff ℝ ∞ (op u T a V) :=
  (plus_smooth hu hV).add ((hT.sub (contDiff_const.mul (dot_smooth hu ha))).sub
    ((lap_smooth ha).mul hu))

theorem hess_grad_smooth (ha : ContDiff ℝ ∞ a) (hu : ContDiff ℝ ∞ u) :
    ContDiff ℝ ∞ (fun x => hess a x (gradient u x) (gradient u x)) :=
  (((grad_smooth ha).fderiv_right (by simp)).clm_apply (grad_smooth hu)).inner ℝ (grad_smooth hu)

theorem gain_continuous (hu : ContDiff ℝ ∞ u) (hT : ContDiff ℝ ∞ T)
    (ha : ContDiff ℝ ∞ a) (hV : ContDiff ℝ ∞ V) (hh : ContDiff ℝ ∞ h)
    (hJ : Continuous J) : Continuous (gain u T a V h J) := by
  have h₁ := (dot_smooth hu hu).continuous
  have h₂ := (dot_smooth hV ha).continuous
  have h₃ := (lap_smooth hh).continuous
  have h₄ := (lap_smooth ha).continuous
  have h₅ := (hess_grad_smooth ha hu).continuous
  have h₆ := (plus_smooth hu hV).continuous
  have h₇ := (dot_smooth hu ha).continuous
  have h₈ := hV.continuous
  have h₉ := hu.continuous
  have h₁₀ := hh.continuous
  have h₁₁ := hT.continuous
  unfold gain bulk minus
  fun_prop

theorem change_continuous (hu : ContDiff ℝ ∞ u) (hT : ContDiff ℝ ∞ T)
    (hV : Continuous V) (hJ : Continuous J) : Continuous (changeEnergy u T V J) := by
  have := (dot_smooth hT hu).continuous
  have h₁ := hu.continuous
  have h₂ := hT.continuous
  unfold changeEnergy
  fun_prop

private theorem squares {p r b : ℝ} :
    2*p*(r+b) - 2*b^2 + (p^2+r^2)/2 ≤ (p+r)^2 :=
  by nlinarith [sq_nonneg (p-2*b),sq_nonneg r]

/-- Pointwise square estimate including all exact divergence terms. -/
theorem gain_pointwise (hu : ContDiff ℝ ∞ u) (hT : ContDiff ℝ ∞ T)
    (ha : ContDiff ℝ ∞ a) (hV : ContDiff ℝ ∞ V) (hh : ContDiff ℝ ∞ h)
    (J : Point d → ℝ) (x : Point d) :
    gain u T a V h J x + changeEnergy u T V J x + div (flux u T a V h) x ≤
      op u T a V x ^ 2 := by
  have hm : mult u T a h x = minus u T a x + (h x + lap a x) * u x := by
    unfold mult minus
    ring
  have he := flux_identity hu hT ha hV hh J x
  rw [hm] at he
  unfold gain op
  linarith only [he,squares (p := plus u V x) (r := minus u T a x)
    (b := (h x + lap a x) * u x)]

theorem integrable_bulk (D : Domain d) {f : Point d → ℝ} (hf : Continuous f) :
    Integrable f D.bulk :=
  (hf.continuousOn.integrableOn_compact D.compact_closure).mono_set subset_closure

/-- Spatial integration by parts in the weighted estimate. -/
theorem gain_integral [NeZero d] (hu : ContDiff ℝ ∞ u) (hT : ContDiff ℝ ∞ T)
    (ha : ContDiff ℝ ∞ a) (hV : ContDiff ℝ ∞ V) (hh : ContDiff ℝ ∞ h) (hJ : Continuous J)
    (h0 : ∀ x ∈ frontier D.carrier, u x = 0)
    (ht : ∀ x ∈ frontier D.carrier, T x = 0)
    (hn : ∀ x ∈ frontier D.carrier, 0 ≤ fderiv ℝ a x (D.normal x)) :
    (∫ x, gain u T a V h J x ∂D.bulk) + (∫ x, changeEnergy u T V J x ∂D.bulk) ≤
      ∫ x, op u T a V x ^ 2 ∂D.bulk := by
  have h₁ := integrable_bulk D (gain_continuous hu hT ha hV hh hJ)
  have h₂ := integrable_bulk D (change_continuous hu hT hV.continuous hJ)
  have h₃ := integrable_bulk D (div_smooth (flux_smooth hu hT ha hV hh)).continuous
  have h₄ := integrable_bulk D ((op_smooth hu hT ha hV).continuous.pow 2)
  refine (le_add_of_nonneg_right (flux_nonneg hu hT ha hV hh h0 ht hn)).trans ?_
  rw [← integral_add' h₁ h₂,← integral_add (h₁.add h₂) h₃]
  exact integral_mono ((h₁.add h₂).add h₃) h₄ (gain_pointwise hu hT ha hV hh J)

end NavierStokes.Observability.Heat
