module

public import NavierStokes.Layers.SmallDerivative
import Mathlib.Tactic.Module

/-! # Heat operator on a separated physical pulse -/

@[expose] public section
noncomputable section

open Set Filter
open scoped ContDiff Topology RealInnerProductSpace

namespace NavierStokes.Domain.TubeWidth

open Layers

variable {d : ℕ} {D : Domain d} (T : D.TubeWidth) {b : Point d → Point d}
  {A : ℝ → Point d → Point d} {f : Profile} {x : Point d}

def curvature (b : Point d → Point d) (x : Point d) :=
  (2:ℝ) • fderiv ℝ b x (T.inward x) + Piola.div T.inward x • b x

theorem inward_squares (hx : x ∈ T.tube) : ∑ i, (T.inward x i)^2 = 1 := by
  have h := T.inward_self hx
  conv_lhs at h => rhs; rw [← sum_axis (T.inward x)]
  simpa only [inner_sum,real_inner_smul_right,axis_inner,sq] using h

theorem pulse_laplace (hx : x ∈ T.tube) (hc : x ∈ D.carrier) (hb : ContDiff ℝ ∞ b)
    (hf : Cell f) (δ θ : ℝ) :
    D.vectorLaplace (T.pulse δ b f θ) x =
      f (T.depth x / δ) θ • D.vectorLaplace b x +
      (dz f (T.depth x / δ) θ * δ⁻¹) • T.curvature b x +
      (dz (dz f) (T.depth x / δ) θ * δ⁻¹^2) • b x := by
  rw [D.vectorLaplace_eq _ hc,D.vectorLaplace_eq b hc]
  simp only [T.pulse_second hx hb hf,Finset.sum_add_distrib,← Finset.smul_sum,
    ← Finset.sum_smul,T.inward_squares hx,one_smul]
  have hs : ∑ i, T.inward x i • fderiv ℝ b x (axis i) = fderiv ℝ b x (T.inward x) := by
    simp_rw [← map_smul,← map_sum,sum_axis]
  rw [hs,curvature,Piola.div_coords ((T.inward_smooth hx).differentiableAt (by simp))]
  module

theorem pulse_time {t : ℝ} (hb : DifferentiableAt ℝ (fun s => A s x) t)
    (hf : Cell f) (δ : ℝ) :
    HasDerivAt (fun s => T.pulse δ (A s) f (s / δ^2) x)
      ((deriv (f (T.depth x / δ)) (t / δ^2) * δ⁻¹^2) • A t x +
        f (T.depth x / δ) (t / δ^2) • deriv (fun s => A s x) t) t := by
  have hg := ((hf.section_trig (T.depth x / δ)).smooth.differentiable (by simp)
    (t / δ^2)).hasDerivAt.comp t ((hasDerivAt_id' t).div_const (δ^2))
  rw [one_div,← inv_pow] at hg
  rw [add_comm]
  exact hg.smul hb.hasDerivAt

def thermal (_T : D.TubeWidth) (A : ℝ → Point d → Point d) (t : ℝ) (x : Point d) :=
  deriv (fun s => A s x) t - D.vectorLaplace (A t) x

def running (δ : ℝ) (A : ℝ → Point d → Point d) (f : Profile) (t : ℝ) :=
  T.pulse δ (A t) f (t/δ^2)

theorem running_heat (hx : x ∈ T.tube) (hc : x ∈ D.carrier)
    (hA : ContDiff ℝ ∞ A.uncurry) (hf : Cell f) (δ t : ℝ) :
    T.thermal (T.running δ A f) t x =
      (heat f (T.depth x / δ) (t/δ^2) * δ⁻¹^2) • A t x -
        (dz f (T.depth x / δ) (t/δ^2) * δ⁻¹) • T.curvature (A t) x +
        f (T.depth x / δ) (t/δ^2) • T.thermal A t x := by
  have hs : ContDiff ℝ ∞ (A t) := hA.comp (contDiff_const.prodMk contDiff_id)
  have ht : ContDiff ℝ ∞ (fun s => A s x) := hA.comp (contDiff_id.prodMk contDiff_const)
  unfold thermal running
  rw [(T.pulse_time (A := A) (ht.differentiable (by simp) t) hf δ).deriv,
    T.pulse_laplace hx hc hs hf,heat]
  unfold dz
  module

end NavierStokes.Domain.TubeWidth
