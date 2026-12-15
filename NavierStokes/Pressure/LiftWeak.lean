module

public import NavierStokes.Pressure.LiftGraph
public import NavierStokes.Pressure.TestPathMomentum

/-!
# Full and corrected variational equations

The time derivative in the corrected equation acts on the homogeneous
velocity alone. The ramp contributes an explicit zeroth-order term.
-/

@[expose] public section

namespace NavierStokes.Pressure
noncomputable section

open Set MeasureTheory Filter
open scoped ContDiff RealInnerProductSpace

variable {d : ℕ} {D : Domain d}

def fullRate (hd : d = 2 ∨ d = 3) (q : D.gradientGraph (Point d)) (v : D.VGraph) : ℝ :=
  ⟪v.val.snd, q.val.snd⟫ +
    D.mixedTrilinear (D.fourEmbed (Point d) hd q) q.val.snd (D.VEmbedFour hd v)

def FullWeak (hd : d = 2 ∨ d = 3) (q : ℝ → D.gradientGraph (Point d)) (a b : ℝ) : Prop :=
  ∀ φ : ℝ → D.VGraph, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ioo a b →
    (∫ t, -⟪D.VEmbed (deriv φ t), (q t).val.fst⟫ + fullRate hd (q t) (φ t)
      ∂timeMeasure a b) = 0

def liftSpeed (w : D.VGraph) (y : D.gradientGraph (Point d)) (h : ℝ) : D.Path :=
  (Ioo 0 h).indicator (fun _ => h⁻¹ • (y.val.fst - D.VEmbed w))

def LiftWeak (hd : d = 2 ∨ d = 3) (w : D.VGraph) (y : D.gradientGraph (Point d))
    (h : ℝ) (z : ℝ → D.VGraph) (T : ℝ) : Prop :=
  ∀ φ : ℝ → D.VGraph, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ioo 0 T →
    (∫ t, -⟪D.VEmbed (deriv φ t), D.VEmbed (z t)⟫ +
      fullRate hd (D.liftGraph_add w y h z t) (φ t) + ⟪D.VEmbed (φ t), liftSpeed w y h t⟫
      ∂timeMeasure 0 T) = 0

end
end NavierStokes.Pressure
