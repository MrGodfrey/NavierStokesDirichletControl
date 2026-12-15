module

public import NavierStokes.Layers.InnerWall
public import NavierStokes.Layers.OuterConstruction
import Mathlib.Tactic.Module

/-! # Matching the outer sums to the two principal transport coefficients -/

@[expose] public section
noncomputable section

open Set Filter
open scoped ContDiff Topology RealInnerProductSpace

namespace NavierStokes.Layers

open Domain Domain.TubeWidth

variable {d : ℕ} {D : Domain d} {ε : ℝ} {T : D.TubeWidth}
  {I J M N : Type} [Fintype I] [Fintype J] [Fintype M] [Fintype N]
  {a : FourierSum d I} {w : Sheet d ℝ} {U Z : Flow d}

theorem scaled_outerY (b : FourierSum d I) (b₁ : FourierSum d J) (b₂ : FourierSum d M)
    (c : FourierSum d I) (c₂ : FourierSum d N)
    (hw : T.OuterSlope ε (modes a) w) (hu : ContDiff ℝ ∞ U.uncurry)
    (hz : TangentField D ε Z) :
    T.ScaledOuter ε (outerY U a b b₁ b₂ c Z c₂) (modes a) (modes b + slowPart U) w
      (T.along (modes b + slowPart U)) (T.along (modes (b₁.append c))) := by
  apply scaled_outer (K := modes (b₁.append c)) (Z := slowPart Z) (J := modes (b₂.append c₂)) _
    (.fourier a) ((Series.fourier b).add (Series.smooth hu)) (.fourier _)
    (.smooth hz.smooth) (.fourier _) hw (fun t _ x hx _ _ => hz.tangent t x hx)
  intro δ t z x
  simp only [outerY,outerZ,FourierSum.run,FourierSum.eval_append,modes,slowPart,
    Pi.add_apply,Pi.smul_apply]
  module

theorem tangent_zero : TangentField D ε 0 :=
  ⟨contDiff_const,by simp,by simp⟩

end NavierStokes.Layers

namespace NavierStokes.Domain.SlipFamily

open Layers TubeWidth

variable {d : ℕ} {D : Domain d} {B : Set (Point d)} {ε κ : ℝ}
    (S : D.SlipFamily B (Ioo 0 ε) κ) (T : D.TubeWidth)
    (A : ∀ i, (S.mode i).Ambient)
    {w : Sheet d ℝ} {U : Flow d} {b : FourierSum d (Fin S.count)}

theorem firstSource_inner (hw : T.OuterSlope ε (modes (S.carrierModes A)) w)
    (b : FourierSum d (Fin S.count)) (hU : ContDiff ℝ ∞ U.uncurry) :
    Inner ε (S.firstSource T (modes (S.carrierModes A)) (modes b + slowPart U) w) := by
  have ho := scaled_outerY b b b b b hw hU tangent_zero
  have hl := (S.thetaSpatial T).scaled Spatial.zero Ordered.zero
  exact ((S.lead_pole T).add (transport_pole hl ho)).series

theorem principal_link
    (h : D.OuterHarmonic ε b)
    (hf : ∀ i, b.g i = wave (S.n i) (-1 / root (S.n i)))
    (hn : ∀ i t, t ∈ Icc 0 ε → ∀ x ∈ frontier D.carrier,
      ⟪D.normal x,b.F i t x⟫ = D.surfaceDiv (S.amplitudeLift T i t) x) :
    (S.principal T).Linked D b := by
  refine ⟨h,fun i => ?_,hn⟩
  rw [principal,hf]
  simp only [peel_tail (S.positive i),peel_wall]

end NavierStokes.Domain.SlipFamily
