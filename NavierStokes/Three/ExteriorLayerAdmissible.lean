module

public import NavierStokes.Three.ExteriorLayerCancel
public import NavierStokes.Potential.MotionLift

/-! # Physical admissibility of a single exterior response -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace Distributions

namespace NavierStokes.Three

open Domain Stress Stress.External.Rigid Layers

variable {D : Domain 3} {Q : Set (Point 3)} {T : D.TubeWidth}
  {ι J : Type} {B C κ δ : ℝ}

namespace Exterior

variable (M : Exterior D Q ι) (T : D.TubeWidth)

variable {s t τ : ℝ} {X : Stress.Osc.Field 3}

theorem oneField_eq (j : ι × Bool)
    (P : Cancels D s t (M.n j.1) (unit j.2) X)
    (R : M.oneResponse T s t j P.modes δ C κ) (τ : ℝ) :
    M.oneField T j R τ = wave (M.n j.1) (unit j.2) (τ/δ^2) • M.A j +
      R.R τ + δ^2 • (P.g (τ/δ^2) • P.V τ) + R.L τ := by
  funext x
  simp [oneField,complexSum,P.eval]

theorem oneField_smooth (j : ι × Bool)
    (P : Cancels D s t (M.n j.1) (unit j.2) X)
    (R : M.oneResponse T s t j P.modes δ C κ) :
    ContDiff ℝ ∞ (M.oneField T j R).uncurry := by
  have hw := (Trig.basic (M.n j.1) (unit j.2)).smooth
  unfold Function.uncurry
  simp only [M.oneField_eq T j P R,Pi.add_apply,Pi.smul_apply]
  exact (((hw.comp (contDiff_fst.div_const _)).smul
    ((M.smooth j).comp contDiff_snd)).add R.repair).add
      (((P.trig.smooth.comp (contDiff_fst.div_const _)).smul P.smooth).const_smul _)
    |>.add R.layer

theorem oneField_sol (j : ι × Bool)
    (P : Cancels D s t (M.n j.1) (unit j.2) X)
    (R : M.oneResponse T s t j P.modes δ C κ) (ht : τ ∈ Icc s t) (r : ℝ) :
    D.SmoothSolenoidal (r • M.oneField T j R τ) := by
  have ha : D.SmoothSolenoidal (M.A j) :=
    (D.waveVelocity_potential (axis 2) (M.H j)).solenoidal.congr (fun _ hx => M.velocity j hx)
  have hr := SmoothSolenoidal.of_piola (TubeWidth.flow_slice R.repair τ).contDiffOn (R.divR τ ht)
  have hl := SmoothSolenoidal.of_piola (TubeWidth.flow_slice R.layer τ).contDiffOn (R.divL τ ht)
  rw [M.oneField_eq T j P R]
  exact ((((ha.smul _).add hr).add (((P.sol τ).smul _).smul _)).add hl).smul r

end Exterior

end NavierStokes.Three
