module

public import NavierStokes.Remainder.HardyGeometry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A compactly supported flux with singular coefficient at the wall -/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ContDiff RealInnerProductSpace ENNReal
noncomputable section

namespace NavierStokes.Domain

open Observability.Heat

variable {d : ℕ} {D : Domain d} {x : Point d}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u : Point d → E}


namespace Defining

variable (F : D.Defining)

def ratio (u : Point d → E) (x : Point d) := ‖u x‖ * (F.f x)⁻¹

def product (u : Point d → E) (x : Point d) := ⟪u x,u x⟫ * (F.f x)⁻¹

def flux (u : Point d → E) (x : Point d) := F.product u x • gradient F.f x

theorem ratio_continuous (hu : ContDiff ℝ ∞ u) (hs : tsupport u ⊆ D.carrier) :
    Continuous (F.ratio u) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x ∈ D.carrier
  · exact hu.continuous.continuousAt.norm.mul
      (F.smooth.continuous.continuousAt.inv₀ (F.pos _ hx).ne')
  apply (continuousAt_const (y := (0:ℝ))).congr_of_eventuallyEq
  filter_upwards [notMem_tsupport_iff_eventuallyEq.mp (mt (@hs x) hx)] with y hy
  simp [ratio,show u y = 0 from hy]

theorem product_smooth (hu : ContDiff ℝ ∞ u) (hs : tsupport u ⊆ D.carrier) :
    ContDiff ℝ ∞ (F.product u) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ D.carrier
  · exact (hu.inner ℝ hu).contDiffAt.mul (F.smooth.contDiffAt.inv (F.pos _ hx).ne')
  apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
  filter_upwards [notMem_tsupport_iff_eventuallyEq.mp (mt (@hs x) hx)] with y hy
  simp [product,show u y = 0 from hy]

theorem flux_smooth (hu : ContDiff ℝ ∞ u) (hs : tsupport u ⊆ D.carrier) :
    ContDiff ℝ ∞ (F.flux u) :=
  (F.product_smooth hu hs).smul (grad_smooth F.smooth)

theorem flux_integral [NeZero d] (hu : ContDiff ℝ ∞ u) (hs : tsupport u ⊆ D.carrier) :
    (∫ x, Observability.Heat.div (F.flux u) x ∂D.bulk) = 0 := by
  have h := div_integral D (F.flux_smooth hu hs)
  have he : (∫ x, ⟪D.normal x,F.flux u x⟫ ∂D.surface) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [D.ae_boundary] with x hx
    simp [flux,product,F.wall x hx]
  rw [he] at h
  exact (mul_eq_zero.mp h).resolve_left (NNReal.coe_ne_zero.mpr (Area.surfaceScale_pos d).ne')

private theorem inv_deriv (hx : x ∈ D.carrier) (v : Point d) :
    fderiv ℝ (fun y => (F.f y)⁻¹) x v = fderiv ℝ F.f x v * (-(F.f x ^ 2)⁻¹) := by
  have he := (hasFDerivAt_inv (F.pos x hx).ne').comp x
    (F.smooth.differentiable (by simp) x).hasFDerivAt
  rw [show fderiv ℝ (fun y => (F.f y)⁻¹) x = _ from he.fderiv]
  rfl

theorem flux_eq (hu : ContDiff ℝ ∞ u) (hs : tsupport u ⊆ D.carrier)
    (hx : x ∈ D.carrier) :
    Observability.Heat.div (F.flux u) x =
      F.ratio u x * ‖u x‖ * lap F.f x - ‖gradient F.f x‖^2 * (F.ratio u x)^2 +
      2 * (F.f x)⁻¹ * ⟪u x,fderiv ℝ u x (gradient F.f x)⟫ := by
  have hd := hu.differentiable (by simp) x
  have hi : DifferentiableAt ℝ (fun y => (F.f y)⁻¹) x :=
    (F.smooth.differentiable (by simp) x).inv (F.pos x hx).ne'
  unfold flux
  rw [div_smul (F.product_smooth hu hs) (grad_smooth F.smooth)]
  unfold product
  rw [fderiv_fun_mul (hd.inner ℝ hd) hi,add_apply,smul_apply,smul_apply,smul_eq_mul,
    smul_eq_mul,F.inv_deriv hx,← inner_gradient_left,real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq,fderiv_inner_apply ℝ hd hd,real_inner_comm (fderiv ℝ u x _)]
  simp only [ratio,lap]
  ring

end Defining

end NavierStokes.Domain
