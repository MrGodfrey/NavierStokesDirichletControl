module

public import NavierStokes.Control.Lift
public import NavierStokes.Spaces.ExtensionFour
public import NavierStokes.Spaces.ConvectionSkew

/-!
# Affine boundary lift in the full gradient graph
-/

@[expose] public section

namespace NavierStokes.Domain
noncomputable section

open Set MeasureTheory Filter
open scoped RealInnerProductSpace

variable {d : ℕ} (D : Domain d)

/-- Forget the zero trace and solenoidality, retaining both components of the jet. -/
def toH1Graph : D.VGraph →L[ℝ] D.gradientGraph (Point d) :=
  D.VGraph.subtypeL.codRestrict (D.gradientGraph (Point d)) fun v => v.property.1.1

@[simp] theorem toH1Graph_val (w : D.VGraph) : (D.toH1Graph w).val = w.val := rfl

@[simp] theorem fourEmbed_toH1Graph (hd : d = 2 ∨ d = 3) (w : D.VGraph) :
    D.fourEmbed (Point d) hd (D.toH1Graph w) = D.VEmbedFour hd w := by
  apply Lp.ext
  exact (fourEmbed_ae hd (D.toH1Graph w)).trans (D.VEmbedFour_ae hd w).symm

def liftGraph (w : D.VGraph) (y : D.gradientGraph (Point d)) (h t : ℝ) :
    D.gradientGraph (Point d) :=
  (1 - min (t/h) 1) • D.toH1Graph w + min (t/h) 1 • y

def liftGraph_add (w : D.VGraph) (y : D.gradientGraph (Point d)) (h : ℝ)
    (z : ℝ → D.VGraph) (t : ℝ) : D.gradientGraph (Point d) :=
  D.toH1Graph (z t) + D.liftGraph w y h t

variable (w : D.VGraph) (y : D.gradientGraph (Point d)) (h : ℝ) (z : ℝ → D.VGraph)

theorem liftGraph_fst (t : ℝ) :
    (D.liftGraph w y h t).val.fst = liftPath (D.VEmbed w) y.val.fst h t := rfl

theorem liftGraph_snd (t : ℝ) :
    (D.liftGraph w y h t).val.snd =
      (1 - min (t/h) 1) • w.val.snd + min (t/h) 1 • y.val.snd := rfl

theorem liftGraph_add_fst (t : ℝ) : (D.liftGraph_add w y h z t).val.fst =
    D.VEmbed (z t) + liftPath (D.VEmbed w) y.val.fst h t := rfl

theorem liftGraph_add_snd (t : ℝ) : (D.liftGraph_add w y h z t).val.snd =
    (z t).val.snd + (D.liftGraph w y h t).val.snd := rfl

theorem liftGraph_add_four (hd : d = 2 ∨ d = 3) (t : ℝ) :
    D.fourEmbed (Point d) hd (D.liftGraph_add w y h z t) =
      D.VEmbedFour hd (z t) + D.fourEmbed (Point d) hd (D.liftGraph w y h t) := by
  rw [liftGraph_add, map_add, fourEmbed_toH1Graph]

theorem continuous_liftGraph : Continuous (D.liftGraph w y h) := by
  have ha : Continuous (fun t : ℝ => min (t/h) 1) := by fun_prop
  exact ((continuous_const.sub ha).smul continuous_const).add (ha.smul continuous_const)

end
end NavierStokes.Domain
