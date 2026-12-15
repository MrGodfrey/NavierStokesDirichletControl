module

public import NavierStokes.Layers.OuterUniform
import Mathlib.Tactic.Abel

/-! # Uniform bounds for the outer residual, regular velocity, and fast primitive -/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
noncomputable section

namespace NavierStokes.Layers

open Domain Domain.TubeWidth

variable {d : ℕ} {J K : Type} {ε κ t θ : ℝ}

variable {D : Domain d} {B : Set (Point d)} {δ : ℝ} {x : Point d}
  {I M N : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype M] [Fintype N]
  {a : FourierSum d I} {b : FourierSum d J} {b₁ : FourierSum d K}
  {b₂ : FourierSum d M} {U Z : Flow d} {hU : ContDiff ℝ ∞ U.uncurry}
  {hZ : ContDiff ℝ ∞ Z.uncurry}

variable (D ε a b b₁ b₂) (c : FourierSum d I) (c₂ : FourierSum d N)

theorem outerResidual_bound (hU : ContDiff ℝ ∞ U.uncurry) (hZ : ContDiff ℝ ∞ Z.uncurry) :
    OuterBound D ε (outerResidual D U a b b₁ b₂ c Z c₂) := by
  have hu : OuterBounds D ε (fun _ => U) := OuterBounds.const hU
  have ha : OuterBounds D ε a.run := OuterBounds.modes _
  have hb : OuterBounds D ε b.run := OuterBounds.modes _
  have he : OuterBounds D ε _ := (OuterBounds.modes b₁).add (OuterBounds.modes b₂).scale
  have hv : OuterBounds D ε _ := (OuterBounds.modes c).add (OuterBounds.const hZ)
  have hk : OuterBounds D ε c₂.run := OuterBounds.modes _
  have hX := hv.add hk.scale
  have hR : OuterBound D ε (outerRate c Z c₂) :=
    ((OuterBound.slow c.trig c.smooth).add (OuterBound.constant
      (F := fun t x => deriv (fun s => Z s x) t) (time_smooth hZ).continuous.continuousOn)).add
        (OuterBound.slow c₂.trig c₂.smooth).scale
  exact ((((hR.sub hX.lap).add (he.mix hu)).add (ha.mix hk)).add
    (((hb.add he.scale).add hu).mix hX)).add (hX.grad.apply hX.value).scale

def regularOuter (U : Flow d) (b : FourierSum d J) (b₁ : FourierSum d K)
    (b₂ : FourierSum d M) (c : FourierSum d I) (Z : Flow d) (c₂ : FourierSum d N)
    (δ : ℝ) : Flow d :=
  b.run δ + δ • b₁.run δ + δ • δ • b₂.run δ + U + δ • (c.run δ + Z) + δ • δ • c₂.run δ

theorem regularOuter_bounds (hU : ContDiff ℝ ∞ U.uncurry) (hZ : ContDiff ℝ ∞ Z.uncurry) :
    OuterBounds D ε (regularOuter U b b₁ b₂ c Z c₂) :=
  (((((OuterBounds.modes b).add (OuterBounds.modes b₁).scale).add
    (OuterBounds.modes b₂).scale.scale).add (OuterBounds.const hU)).add
      ((OuterBounds.modes c).add (OuterBounds.const hZ)).scale).add
        (OuterBounds.modes c₂).scale.scale

theorem outerY_decomposition (U Z : Flow d) (δ : ℝ) :
    outerY U a b b₁ b₂ c Z c₂ δ = δ⁻¹ • a.run δ + regularOuter U b b₁ b₂ c Z c₂ δ := by
  simp only [outerY,outerZ,regularOuter,smul_smul,sq,add_assoc]

theorem outerY_smooth (hU : ContDiff ℝ ∞ U.uncurry) (hZ : ContDiff ℝ ∞ Z.uncurry) (δ : ℝ) :
    ContDiff ℝ ∞ (outerY U a b b₁ b₂ c Z c₂ δ).uncurry := by
  rw [outerY_decomposition]
  exact ((a.run_smooth δ).const_smul δ⁻¹).add
    (((((((b.run_smooth δ).add ((b₁.run_smooth δ).const_smul δ)).add
      (((b₂.run_smooth δ).const_smul δ).const_smul δ)).add hU).add
        (((c.run_smooth δ).add hZ).const_smul δ)).add
          (((c₂.run_smooth δ).const_smul δ).const_smul δ)))

namespace FourierSum

def gradModes (a : FourierSum d I) (i : I) (t : ℝ) (x : Point d) :=
  fderiv ℝ (a.F i t) x

omit [Fintype I] in
theorem gradModes_smooth (i : I) : ContDiff ℝ ∞ (a.gradModes i).uncurry :=
  spatial_smooth (a.smooth i)

def gradPrimitive (a : FourierSum d I) := runModes (fun i => periodicPrimitive (a.g i)) a.gradModes

def gradSlowRate (a : FourierSum d I) := slowRate (fun i => periodicPrimitive (a.g i)) a.gradModes

theorem gradPrimitive_smooth (δ : ℝ) : ContDiff ℝ ∞ (a.gradPrimitive δ).uncurry :=
  runModes_smooth (fun i => (a.trig i).primitive_spec.1) a.gradModes_smooth δ

theorem gradPrimitive_bound : OuterBound D ε a.gradPrimitive :=
  OuterBound.modes (fun i => (a.trig i).primitive_spec.1)
    (fun i => (a.gradModes_smooth i).continuous.continuousOn)

theorem gradSlowRate_bound : OuterBound D ε a.gradSlowRate :=
  OuterBound.slow (fun i => (a.trig i).primitive_spec.1) a.gradModes_smooth

theorem gradPrimitive_deriv (hz : ∀ i, avg (a.g i) = 0) (δ t : ℝ) (x : Point d) :
    deriv (fun s => a.gradPrimitive δ s x) t - (δ^2)⁻¹ • fderiv ℝ (a.run δ t) x =
      a.gradSlowRate δ t x := by
  have h := runModes_deriv (fun i => (a.trig i).primitive_spec.1) a.gradModes_smooth δ t x
  have he : (fun i => deriv (periodicPrimitive (a.g i))) = a.g := by
    funext i θ
    exact ((a.trig i).primitive_spec.2.2 θ).deriv.trans (by rw [hz,sub_zero])
  rw [he] at h
  rw [gradPrimitive,h.deriv,run,eval_grad]
  exact add_sub_cancel_right _ _

end FourierSum

end NavierStokes.Layers
