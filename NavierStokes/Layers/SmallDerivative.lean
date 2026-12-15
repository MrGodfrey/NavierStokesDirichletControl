module

public import NavierStokes.Layers.SmallPulse
import Mathlib.Tactic.Module

/-! # Physical spatial derivatives with a fast depth variable -/

@[expose] public section
noncomputable section

open Set Filter
open scoped ContDiff Topology RealInnerProductSpace

namespace NavierStokes.Domain.TubeWidth

open Layers

variable {d : ℕ} {D : Domain d} (T : D.TubeWidth) {b : Point d → Point d}
  {f : Profile} {x : Point d}

theorem pulse_smooth (hx : x ∈ T.tube) (hb : ContDiffAt ℝ ∞ b x)
    (hf : Cell f) (δ θ : ℝ) : ContDiffAt ℝ ∞ (T.pulse δ b f θ) x :=
  ((hf.radial θ).contDiffAt.comp x ((T.depth_smooth hx).div_const δ)).smul hb

theorem pulse_deriv (hx : x ∈ T.tube) (hb : DifferentiableAt ℝ b x)
    (hf : Cell f) (δ θ : ℝ) (v : Point d) :
    fderiv ℝ (T.pulse δ b f θ) x v =
      f (T.depth x / δ) θ • fderiv ℝ b x v +
      (dz f (T.depth x / δ) θ * δ⁻¹ * ⟪T.inward x,v⟫) • b x := by
  have hd : HasFDerivAt (fun z => T.depth z / δ) (δ⁻¹ • fderiv ℝ T.depth x) x := by
    simpa only [Pi.smul_def,smul_eq_mul,div_eq_inv_mul] using
      ((T.depth_smooth hx).differentiableAt (by simp)).hasFDerivAt.const_smul δ⁻¹
  have hh : HasDerivAt (fun z => f z θ) (dz f (T.depth x / δ) θ) (T.depth x / δ) :=
    ((hf.radial θ).differentiable (by simp) _).hasDerivAt
  have he := (hh.comp_hasFDerivAt x hd).smul hb.hasFDerivAt
  change fderiv ℝ (((fun z => f z θ) ∘ (fun z => T.depth z / δ)) • b) x v = _
  rw [he.fderiv,add_apply,smul_apply,ContinuousLinearMap.smulRight_apply,
    smul_apply,smul_apply,T.depth_deriv hx,smul_eq_mul,smul_eq_mul,← mul_assoc]
  rfl

theorem axis_inner (x : Point d) (i : Fin d) : ⟪x,axis i⟫ = x i := by
  simp [axis,EuclideanSpace.inner_single_right]

theorem pulse_deriv_axis (hx : x ∈ T.tube) (hb : DifferentiableAt ℝ b x)
    (hf : Cell f) (δ θ : ℝ) (i : Fin d) :
    fderiv ℝ (T.pulse δ b f θ) x (axis i) =
      T.pulse δ (fun z => fderiv ℝ b z (axis i)) f θ x +
      δ⁻¹ • T.pulse δ (fun z => T.inward z i • b z) (dz f) θ x := by
  rw [T.pulse_deriv hx hb hf]
  simp only [pulse,axis_inner]
  module

theorem pulse_second (hx : x ∈ T.tube) (hb : ContDiff ℝ ∞ b)
    (hf : Cell f) (δ θ : ℝ) (i : Fin d) :
    fderiv ℝ (fun y => fderiv ℝ (T.pulse δ b f θ) y (axis i)) x (axis i) =
      f (T.depth x / δ) θ • fderiv ℝ (fun y => fderiv ℝ b y (axis i)) x (axis i) +
      (2 * dz f (T.depth x / δ) θ * δ⁻¹) • (T.inward x i • fderiv ℝ b x (axis i)) +
      (dz f (T.depth x / δ) θ * δ⁻¹) • (fderiv ℝ (fun z => T.inward z i) x (axis i) • b x) +
      (dz (dz f) (T.depth x / δ) θ * δ⁻¹ ^ 2) • ((T.inward x i)^2 • b x) := by
  let u := fun z => fderiv ℝ b z (axis i)
  let v := fun z => T.inward z i • b z
  have hu : ContDiffAt ℝ ∞ u x :=
    (hb.contDiffAt.fderiv_right (by simp)).clm_apply contDiffAt_const
  have hn : ContDiffAt ℝ ∞ (fun z => T.inward z i) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt.comp x (T.inward_smooth hx)
  have hv : ContDiffAt ℝ ∞ v x := hn.smul hb.contDiffAt
  have he : (fun y => fderiv ℝ (T.pulse δ b f θ) y (axis i)) =ᶠ[𝓝 x]
      T.pulse δ u f θ + δ⁻¹ • T.pulse δ v (dz f) θ :=
    (T.isOpen_tube.eventually_mem hx).mono fun y hy =>
      T.pulse_deriv_axis hy (hb.differentiable (by simp) _) hf δ θ i
  have h₁ := (T.pulse_smooth hx hu hf δ θ).differentiableAt (by simp)
  have h₂ := (T.pulse_smooth hx hv hf.dz_mem δ θ).differentiableAt (by simp)
  rw [he.fderiv_eq,fderiv_add h₁ (h₂.const_smul _),fderiv_const_smul h₂,add_apply,smul_apply,
    T.pulse_deriv hx (hu.differentiableAt (by simp)) hf,
    T.pulse_deriv hx (hv.differentiableAt (by simp)) hf.dz_mem]
  unfold v u
  rw [fderiv_fun_smul (hn.differentiableAt (by simp)) (hb.differentiable (by simp) _),
    add_apply,smul_apply,ContinuousLinearMap.smulRight_apply]
  simp only [axis_inner]
  module

end NavierStokes.Domain.TubeWidth
