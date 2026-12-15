module

public import NavierStokes.Stress.Transport
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Pressure-corrected moments for real wave profiles

The bilinear expression is the real cross term of (DE).
A complex profile contributes its real and imaginary profiles separately.
The surface measure in this library is Hausdorff measure, so the positive
dimensional scale multiplies the volume moment.
-/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace NavierStokes.Domain

variable {d : ℕ} (D : Domain d)

structure RigidTest (K : Point d → Point d) : Prop where
  smooth : ContDiffOn ℝ ∞ K (closure D.carrier)
  skew : ∀ x ∈ D.carrier, ∀ v w, ⟪v,fderiv ℝ K x w⟫ + ⟪w,fderiv ℝ K x v⟫ = 0

variable {D} {A B K : Point d → Point d}

theorem RigidTest.constant (D : Domain d) (v : Point d) : D.RigidTest (fun _ => v) :=
  ⟨contDiffOn_const,fun x _ _ _ => by simp⟩

theorem RigidTest.solenoidal (h : D.RigidTest K) : D.SmoothSolenoidal K := by
  refine ⟨h.smooth,fun x hx => Finset.sum_eq_zero fun i _ => ?_⟩
  have he := h.skew x hx (axis i) (axis i)
  have hz : ⟪axis i,fderiv ℝ K x (axis i)⟫ = 0 := by linarith
  change fderiv ℝ ((EuclideanSpace.proj (𝕜 := ℝ) i) ∘ K) x (axis i) = 0
  rw [fderiv_comp x (EuclideanSpace.proj i).differentiableAt
    (closure_diff_at h.smooth hx), ContinuousLinearMap.fderiv]
  simpa [axis,EuclideanSpace.inner_single_left] using hz

def crossForce (A B : Point d → Point d) (x : Point d) : Point d :=
  (1/2 : ℝ) • (fderiv ℝ B x (A x) + fderiv ℝ A x (B x) -
    gradient (fun y => ⟪A y,B y⟫) x)

def meanForce (A : Point d → Point d) (x : Point d) : Point d :=
  (1/2 : ℝ) • crossForce A A x

theorem meanForce_eq (A : Point d → Point d) (x : Point d) :
    meanForce A x = (1/2 : ℝ) • fderiv ℝ A x (A x) -
      (1/4 : ℝ) • gradient (fun y => ‖A y‖ ^ 2) x := by
  simp only [meanForce,crossForce,real_inner_self_eq_norm_sq]
  module

theorem RigidTest.crossForce_pair (h : D.RigidTest K)
    (ha : ContDiffOn ℝ ∞ A (closure D.carrier)) (hb : ContDiffOn ℝ ∞ B (closure D.carrier))
    {x : Point d} (hx : x ∈ D.carrier) :
    ⟪crossForce A B x,K x⟫ =
      1/2 * (fderiv ℝ (fun y => ⟪B y,K y⟫) x (A x) +
        fderiv ℝ (fun y => ⟪A y,K y⟫) x (B x) -
        fderiv ℝ (fun y => ⟪A y,B y⟫) x (K x)) := by
  rw [crossForce,real_inner_smul_left,inner_sub_left,inner_add_left,inner_gradient_left,
    fderiv_inner_apply ℝ (closure_diff_at hb hx) (closure_diff_at h.smooth hx),
    fderiv_inner_apply ℝ (closure_diff_at ha hx) (closure_diff_at h.smooth hx)]
  rw [show ⟪B x,fderiv ℝ K x (A x)⟫ = -⟪A x,fderiv ℝ K x (B x)⟫ from
    eq_neg_of_add_eq_zero_left (h.skew x hx _ _)]
  ring

variable [NeZero d]

theorem RigidTest.crossForce_moment (h : D.RigidTest K)
    (ha : D.SmoothSolenoidal A) (hb : D.SmoothSolenoidal B) :
    (Area.surfaceScale d : ℝ) * (∫ x, ⟪crossForce A B x,K x⟫ ∂D.bulk) =
      1/2 * (∫ x, ⟪B x,K x⟫ * ⟪D.normal x,A x⟫ + ⟪A x,K x⟫ * ⟪D.normal x,B x⟫ -
        ⟪A x,B x⟫ * ⟪D.normal x,K x⟫ ∂D.surface) := by
  have hu := hb.smooth.inner ℝ h.smooth
  have hv := ha.smooth.inner ℝ h.smooth
  have hw := ha.smooth.inner ℝ hb.smooth
  have hi := bulk_deriv_int hu ha.smooth.continuousOn
  have hj := bulk_deriv_int hv hb.smooth.continuousOn
  have hk := bulk_deriv_int hw h.smooth.continuousOn
  have hi' := wall_transport_int hu ha.smooth.continuousOn
  have hj' := wall_transport_int hv hb.smooth.continuousOn
  have hk' := wall_transport_int hw h.smooth.continuousOn
  have he := integral_congr_ae (μ := D.bulk) ((ae_restrict_mem
    (μ := volume) D.isOpen.measurableSet).mono fun x hx =>
      h.crossForce_pair ha.smooth hb.smooth hx)
  erw [he,integral_const_mul,integral_sub (hi.add hj) hk,integral_add hi hj,
    integral_sub (hi'.add hj') hk',integral_add hi' hj',
    ha.transport hu,hb.transport hv,h.solenoidal.transport hw]
  ring

theorem RigidTest.meanForce_moment (h : D.RigidTest K)
    (ha : D.SmoothSolenoidal A)
    (ht : ∀ x ∈ frontier D.carrier, ⟪D.normal x,A x⟫ = 0) :
    (Area.surfaceScale d : ℝ) * (∫ x, ⟪meanForce A x,K x⟫ ∂D.bulk) =
      -(1/4) * ∫ x, ⟪D.normal x,K x⟫ * ‖A x‖^2 ∂D.surface := by
  simp only [meanForce,real_inner_smul_left]
  rw [integral_const_mul,mul_left_comm, h.crossForce_moment ha ha]
  have he : (∫ x, ⟪A x,K x⟫ * ⟪D.normal x,A x⟫ + ⟪A x,K x⟫ * ⟪D.normal x,A x⟫ -
      ⟪A x,A x⟫ * ⟪D.normal x,K x⟫ ∂D.surface) =
      ∫ x, -(⟪D.normal x,K x⟫ * ‖A x‖^2) ∂D.surface := by
    apply integral_congr_ae
    filter_upwards [D.ae_boundary] with x hx
    simp [ht x hx,mul_comm]
  rw [he,integral_neg]
  ring

end NavierStokes.Domain
