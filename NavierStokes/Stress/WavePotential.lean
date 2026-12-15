module

public import NavierStokes.Stress.ForceSupport
public import NavierStokes.Potential.HarmonicConstant

/-!
# Neumann waves from a scalar actuator

The actuator direction is arbitrary. In particular this constructs horizontal
waves in the plane and vertical waves in three dimensions.
-/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ContDiff RealInnerProductSpace Distributions

noncomputable section

namespace NavierStokes.Domain

open Potential

variable {d : ℕ} (D : Domain d) (v : Point d)

def waveSource : 𝓓(D.region, ℝ) →L[ℝ] 𝓓(D.region, ℝ) := -TestFunction.lineDerivCLM ℝ v

variable (H : 𝓓(D.region, ℝ))

theorem waveSource_apply (x : Point d) : D.waveSource v H x = -fderiv ℝ H x v := by
  change -(partialTest v H x) = _
  rw [partialTest_coe]

theorem waveSource_mean : (∫ x, D.waveSource v H x) = 0 := by
  change (∫ x, -(partialTest v H x)) = 0
  rw [integral_neg,integral_partialTest_zero,neg_zero]

variable [NeZero d]

def waveVelocity (x : Point d) : Point d :=
  D.testVelocity (D.waveSource v H) x + H x • v

theorem waveVelocity_eq {x : Point d} (hx : x ∉ tsupport H) :
    D.waveVelocity v H x = D.testVelocity (D.waveSource v H) x := by
  rw [waveVelocity,image_eq_zero_of_notMem_tsupport hx,zero_smul,add_zero]

theorem waveVelocity_wall {x : Point d} (hx : x ∈ frontier D.carrier) :
    D.waveVelocity v H x = D.testVelocity (D.waveSource v H) x :=
  D.waveVelocity_eq v H (fun h => hx.2 (D.isOpen.interior_eq.symm ▸
    (show x ∈ D.carrier from H.tsupport_subset h)))

theorem waveVelocity_potential : D.IsPotential (tsupport H) (D.waveVelocity v H) := by
  let ψ := D.waveSource v H
  refine ⟨(D.testVelocity_smooth ψ).add (H.contDiff.contDiffOn.smul contDiffOn_const),
    ?_,?_,⟨D.testPotential ψ,(D.testPotential_smooth ψ).1,fun x hx =>
      D.waveVelocity_eq v H hx.2⟩⟩
  · intro x hx
    have he (i : Fin d) :
        fderiv ℝ (fun y => D.waveVelocity v H y i) x (axis i) =
        fderiv ℝ (fun y => D.testVelocity ψ y i) x (axis i) +
        v i * fderiv ℝ H x (axis i) := by
      have h : DifferentiableAt ℝ (fun y => D.testVelocity ψ y i) x := (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp x
        (closure_diff_at (D.testVelocity_smooth ψ) hx)
      change fderiv ℝ ((fun y => D.testVelocity ψ y i) +
        (fun y => H y * v i)) x (axis i) = _
      have hH := H.contDiff.differentiable (by simp) x
      rw [fderiv_add h (hH.mul_const _), fderiv_fun_mul hH (differentiableAt_const _)]
      simp
    simp_rw [he]
    rw [Finset.sum_add_distrib,D.testVelocity_div ψ (D.waveSource_mean v H) hx,
      show ψ x = _ from D.waveSource_apply v H x]
    conv_lhs => lhs; rw [← sum_axis v,map_sum]
    simp only [map_smul,smul_eq_mul,neg_add_cancel]
  intro x hx
  rw [D.waveVelocity_wall v H hx,D.testVelocity_tangent _ hx]

theorem waveForce_compact :
    ContDiff ℝ ∞ (D.carrier.indicator (meanForce (D.waveVelocity v H))) ∧
    HasCompactSupport (D.carrier.indicator (meanForce (D.waveVelocity v H))) ∧
    tsupport (D.carrier.indicator (meanForce (D.waveVelocity v H))) ⊆ tsupport H :=
  (D.waveVelocity_potential v H).meanForce_compact H.hasCompactSupport H.tsupport_subset

theorem waveForce_moment {K : Point d → Point d} (hk : D.RigidTest K) :
    (Area.surfaceScale d : ℝ) * (∫ x, ⟪meanForce (D.waveVelocity v H) x,K x⟫ ∂D.bulk) =
      -(1/4) * ∫ x, ⟪D.normal x,K x⟫ * ‖D.testVelocity (D.waveSource v H) x‖^2 ∂D.surface := by
  have ha := D.waveVelocity_potential v H
  rw [hk.meanForce_moment ha.solenoidal ha.tangent]
  congr 1
  apply integral_congr_ae
  filter_upwards [D.ae_boundary] with x hx
  rw [D.waveVelocity_wall v H hx]

end NavierStokes.Domain
