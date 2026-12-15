module

public import NavierStokes.Layers.InnerBulk
public import NavierStokes.Layers.SharpTotal

/-! # Leading transport and heat source on the wall -/

@[expose] public section
noncomputable section

open Set Filter
open scoped ContDiff Topology RealInnerProductSpace

namespace NavierStokes.Domain.TubeWidth

open Layers

variable {d : ℕ} {D : Domain d}

def advective (a A U : VectorSheet d) (w n N : Sheet d ℝ) : VectorSheet d :=
  fun t x z θ => dx a t x z θ (A t x z θ) +
    dx A t x z θ (a t x z θ + A t x z θ) +
      w t x z θ • (z • U t x z θ) + (n t x z θ + N t x z θ) • U t x z θ

def tangentPart (D : Domain d) (A : VectorSheet d) : VectorSheet d :=
  fun t x z θ => A t x z θ - ⟪D.normalExtension x,A t x z θ⟫ • D.normalExtension x

def modes {ι : Type} [Fintype ι] (F : FourierSum d ι) : VectorSheet d :=
  fun t x _ θ => F.eval t θ x

def slowPart (U : Flow d) : VectorSheet d := fun t x _ _ => U t x

end NavierStokes.Domain.TubeWidth

namespace NavierStokes.Domain.SlipFamily

open Layers TubeWidth

variable {d : ℕ} {D : Domain d} {B : Set (Point d)} {ε κ : ℝ}
  (S : D.SlipFamily B (Ioo 0 ε) κ) (T : D.TubeWidth)

def thetaFront : VectorSheet d :=
  ∑ i, T.front (S.amplitudeLift T i) (peel (S.n i) (-1))

def thetaBack : VectorSheet d :=
  ∑ i, T.back (S.amplitudeLift T i) (radialTail (peel (S.n i) (-1)))

def thetaRadial : VectorSheet d :=
  ∑ i, T.front (S.amplitudeLift T i) (dz (peel (S.n i) (-1)))

def thetaExtra : VectorSheet d :=
  ∑ i, T.back (S.amplitudeLift T i) (dz (radialTail (peel (S.n i) (-1))))

def thetaHeat : VectorSheet d :=
  ∑ i, fun t x z θ => -(dz (peel (S.n i) (-1)) z θ) • T.bend (S.amplitudeLift T i) t x

def firstSource (a H : VectorSheet d) (w : Sheet d ℝ) : VectorSheet d :=
  S.thetaHeat T + advective a (S.thetaFront T) (S.thetaRadial T) w
    (T.along H) (T.along (S.thetaBack T))

theorem thetaSpatial :
    T.Spatial ε (S.lead T) (S.thetaFront T) (S.thetaBack T) (S.thetaRadial T) (S.thetaExtra T) :=
  Spatial.sum fun i => T.moving_spatial (S.amplitudeLift_smooth T i)
    (S.amplitudeLift_support T i) (S.amplitudeLift_tangent T i) (peel_mem (S.positive i) _)

end NavierStokes.Domain.SlipFamily
