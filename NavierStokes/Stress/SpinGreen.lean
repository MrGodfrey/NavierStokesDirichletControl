module

public import NavierStokes.Stress.ScalarCone
public import NavierStokes.Layers.CollarFlux
public import NavierStokes.Layers.CollarNeumann
public import NavierStokes.Spaces.Whitney
import Mathlib.Tactic.Ring

/-! # Surface Green identity for an ambient tangent field -/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace NavierStokes.Domain

variable {d : ℕ} {D : Domain d} {A : Point d → Point d} {f : Point d → ℝ}

theorem wallAxis_sum {x : Point d} (hx : x ∈ frontier D.carrier)
    {w : Point d} (ht : ⟪D.normal x,w⟫ = 0) :
    ∑ i, w i • D.wallAxis i x = w := by
  have he : ∑ i, w i * D.normal x i = 0 := by
    conv_rhs => rw [← ht]
    conv_rhs => rw [← sum_axis w]
    rw [inner_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [real_inner_smul_right,Potential.inner_axis]
  simp only [wallAxis,D.normalExtension_eq hx,smul_sub,Finset.sum_sub_distrib,sum_axis,
    ← mul_smul,← Finset.sum_smul,he,zero_smul,sub_zero]

theorem surfaceDiv_smul_fun (hf : ContDiff ℝ ∞ f) (ha : ContDiff ℝ ∞ A)
    {x : Point d} (hx : x ∈ frontier D.carrier) (ht : ⟪D.normal x,A x⟫ = 0) :
    D.surfaceDiv (fun y => f y • A y) x =
      f x * D.surfaceDiv A x + fderiv ℝ f x (A x) := by
  have h := ((hf.differentiable (by simp) x).hasFDerivAt.smul
    (ha.differentiable (by simp) x).hasFDerivAt)
  change D.surfaceDiv (f • A) x = _
  conv_rhs => rhs; rw [← wallAxis_sum hx ht,map_sum]
  simp only [surfaceDiv,h.fderiv,add_apply,smul_apply,ContinuousLinearMap.smulRight_apply,
    PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,map_smul,Finset.sum_add_distrib,Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

variable [NeZero d]

theorem integral_surfaceDiv (ha : ContDiff ℝ ∞ A)
    (ht : ∀ x ∈ frontier D.carrier, ⟪D.normal x,A x⟫ = 0) :
    (∫ x, D.surfaceDiv A x ∂D.surface) = 0 := by
  let P : D.TailProfile := {
    field := fun _ _ => 0
    tail := fun _ => A
    smooth := contDiff_const
    regular := ha.comp contDiff_snd
    tangent := fun _ _ _ _ => inner_zero_right _
    tail_tangent := fun _ _ => ht
    radial := fun z _ y _ => by simpa using hasDerivAt_const z (A y) }
  exact P.integral_Q_zero

theorem surface_green (hf : ContDiff ℝ ∞ f) (ha : ContDiff ℝ ∞ A)
    (ht : ∀ x ∈ frontier D.carrier, ⟪D.normal x,A x⟫ = 0) :
    (∫ x, f x * D.surfaceDiv A x ∂D.surface) =
      -(∫ x, fderiv ℝ f x (A x) ∂D.surface) := by
  have he := integral_surfaceDiv (hf.smul ha) (D := D) (fun x hx => by
    change ⟪D.normal x,f x • A x⟫ = 0
    rw [real_inner_smul_right,ht x hx,mul_zero])
  have hi := integrable_on_support D.compact_boundary D.ae_boundary
    (hf.mul (D.surfaceDiv_smooth ha)).continuous.continuousOn
  have hj := integrable_on_support D.compact_boundary D.ae_boundary
    ((hf.continuous_fderiv (by simp)).clm_apply ha.continuous).continuousOn
  apply eq_neg_of_add_eq_zero_left
  rw [← integral_add hi hj,← he]
  exact integral_congr_ae (D.ae_boundary.mono fun x hx =>
    (surfaceDiv_smul_fun hf ha hx (ht x hx)).symm)

end NavierStokes.Domain
