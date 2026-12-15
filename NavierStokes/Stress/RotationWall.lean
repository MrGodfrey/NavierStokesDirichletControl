module

public import NavierStokes.Stress.RotationAverage
import Mathlib.Tactic.Ring

@[expose] public section

namespace NavierStokes.Stress.Rotation

noncomputable section

open Set Smooth Filter Topology
open scoped ContDiff RealInnerProductSpace Distributions

open Domain Line

open External External.Rigid MeasureTheory BoxVolume

variable {D : Domain 3} {I K : Set ℝ} {Q : Set (Point 3)} {f : Fin 3 → Smooth (SpaceTime 3)}

open Layers Osc

variable {p : Point 3} (B : Data D I Q)

def aFactor (i : Index) (θ : ℝ) := wave (tone i) (sign i) θ

def bFactor (i : Index) (θ : ℝ) := wave (tone i) (-sign i / root (tone i)) θ

def Data.A (t θ : ℝ) := Osc.synthesis (fun i => aFactor i θ) (fun i => (B.W i).A t)

def Data.normal (t θ : ℝ) (x : Point 3) :=
  ∑ i, bFactor i θ * D.surfaceDiv ((B.W i).A t) x

theorem Data.A_smooth (t θ : ℝ) : ContDiff ℝ ∞ (B.A t θ) :=
  synthesis_smooth _ (fun i => Regular.slice (B.W i).smooth t)

theorem Data.A_tangent (t θ : ℝ) {x : Point 3} (hx : x ∈ frontier D.carrier) :
    ⟪D.normal x,B.A t θ x⟫ = 0 := by
  simp only [A,Osc.synthesis,inner_sum,real_inner_smul_right,fun i => (B.W i).tangent t x hx,
    mul_zero,Finset.sum_const_zero]

theorem Data.A_div (t θ : ℝ) {x : Point 3} (hx : x ∈ D.carrier) :
    Piola.div (B.A t θ) x = 0 :=
  synthesis_div (fun i => aFactor i θ) (A := fun i => (B.W i).A t)
    (fun i => Regular.slice (B.W i).smooth t)
    (fun i => solenoidal_div ((B.W i).spatial t).solenoidal hx)

theorem Data.normal_continuous (t θ : ℝ) : Continuous (B.normal t θ) :=
  continuous_finsetSum _ fun i _ => continuous_const.mul
    (D.surfaceDiv_smooth (Regular.slice (B.W i).smooth t)).continuous

theorem Data.pulseMoment_eq (p : Point 3) (t θ : ℝ) :
    B.pulseMoment p t θ = (∫ x, ⟪B.A t θ x,field p x⟫ * B.normal t θ x ∂D.surface) /
      (Area.surfaceScale 3 : ℝ) := by
  let a (i : Index) (x : Point 3) := ⟪(B.W i).A t x,field p x⟫
  let b (i : Index) := D.surfaceDiv ((B.W i).A t)
  have hi (ij : Index × Index) :
      Integrable (fun x => phasePair ij.1 ij.2 θ * (a ij.1 x * b ij.2 x)) D.surface :=
    wallIntegral (continuous_const.mul
      ((((Regular.slice (B.W ij.1).smooth t).continuous).inner (𝕜 := ℝ)
        (field p).continuous).mul (D.surfaceDiv_smooth (Regular.slice (B.W ij.2).smooth t)).continuous))
  rw [pulseMoment]
  congr 1
  simp_rw [B.weight_integral,← integral_const_mul]
  rw [← integral_finsetSum _ (fun i _ => hi i)]
  apply integral_congr_ae
  filter_upwards with x
  rw [Fintype.sum_prod_type]
  simp only [A,Osc.synthesis,normal,sum_inner,real_inner_smul_left,
    Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  dsimp only [a,b]
  change aFactor j θ * bFactor i θ * (_ * _) = _
  ring

abbrev Data.Layer (T : D.TubeWidth) (a b : ℝ) {J : Type} [Fintype J] (c : FourierSum 3 J)
    (δ C κ : ℝ) :=
  ComplexResponse T a b tone sign (fun i => (B.W i).A) c δ C κ

variable {B} {T : D.TubeWidth} {a b t δ C κ : ℝ} {J : Type} [Fintype J] {c : FourierSum 3 J}

set_option maxHeartbeats 550000 in
theorem normal_approx (S : B.Layer T a b c δ C κ) (ht : t ∈ Icc a b) {x : Point 3}
    (hx : x ∈ frontier D.carrier) :
    |⟪D.normal x,S.R t x⟫ - δ * B.normal t (angle δ t) x| ≤ C*δ^2 := by
  let q := fun i => D.surfaceDiv ((B.W i).A t)
  have hq (i) : ContDiff ℝ ∞ (q i) :=
    D.surfaceDiv_smooth (Regular.slice (B.W i).smooth t)
  have he (i) := T.repair_solenoidal (hq i).contDiffOn
    (integral_surfaceDiv (Regular.slice (B.W i).smooth t) ((B.W i).tangent t))
  let L := fun z => ∑ i, bFactor i (angle δ t) • T.repair (q i) z
  have hL : ContinuousOn L (closure D.carrier) :=
    continuousOn_finsetSum _ fun i _ => (continuousOn_const (c := bFactor i (angle δ t))).smul (he i).smooth.continuousOn
  have hR : ContinuousOn (fun z => ‖S.R t z - δ • L z‖) (closure D.carrier) :=
    ((Regular.slice S.repair t).continuous.continuousOn.sub ((continuousOn_const (c := δ)).smul hL)).norm
  have hh := le_on_closure (f := fun z => ‖S.R t z - δ • L z‖)
    (g := fun _ => C*δ^2) (by simpa only [L,bFactor,angle,q] using S.leading t ht) hR continuousOn_const (frontier_subset_closure hx)
  have hm : ⟪D.normal x,L x⟫ = B.normal t (angle δ t) x := by
    simp only [L,inner_sum,real_inner_smul_right,
      fun i => T.repair_normal (hq i).contDiffOn hx]
    rfl
  rw [← hm,← real_inner_smul_right,← inner_sub_right]
  apply (abs_real_inner_le_norm _ _).trans
  rwa [D.normal_unit hx,one_mul]

end
end NavierStokes.Stress.Rotation
