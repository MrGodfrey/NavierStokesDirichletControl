module

public import NavierStokes.Energy.DriftForce
public import NavierStokes.Energy.PhysicalLimitEnergy
public import NavierStokes.Pressure.LiftCorrection
import Mathlib.Tactic.Ring

/-!
# The equation for a homogeneous correction

The two linear convection terms both have the derivative on the test.
The drift therefore takes only an L⁴ velocity as input. For each fixed
lift the remaining time-dependent force is square integrable in V'.
-/

@[expose] public section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped RealInnerProductSpace

noncomputable section

namespace NavierStokes.Energy

variable {X V G J : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
    [TopologicalSpace J]

def fluxOperator (F : X → X → StrongDual ℝ V)
    (h₁ : ∀ a b c, F (a+b) c = F a c + F b c)
    (h₂ : ∀ (r : ℝ) a b, F (r • a) b = r • F a b)
    (h₃ : ∀ a b c, F a (b+c) = F a b + F a c)
    (h₄ : ∀ (r : ℝ) a b, F a (r • b) = r • F a b)
    (C : ℝ) (hC : ∀ x y, ‖F x y‖ ≤ C * ‖x‖ * ‖y‖) :
    X →L[ℝ] X →L[ℝ] StrongDual ℝ V :=
  (LinearMap.mk₂ ℝ F h₁ h₂ h₃ h₄).mkContinuous₂ C hC

def crossOperator {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B : X →L[ℝ] X →L[ℝ] E) : X →L[ℝ] X →L[ℝ] E := -B - B.flip

def laplaceLoad (P : V →L[ℝ] G) (x : G) : StrongDual ℝ V :=
  InnerProductSpace.toDual ℝ V (ContinuousLinearMap.adjoint (𝕜 := ℝ) P x)

theorem laplaceLoad_apply (P : V →L[ℝ] G) (x : G) (v : V) :
    laplaceLoad P x v = ⟪P v,x⟫ := by
  rw [laplaceLoad,InnerProductSpace.toDual_apply_apply,adjoint_inner_left,real_inner_comm]

theorem laplaceLoad_continuous (P : V →L[ℝ] G) : Continuous (laplaceLoad P) :=
  (InnerProductSpace.toDual ℝ V).continuous.comp
    (ContinuousLinearMap.adjoint (𝕜 := ℝ) P).continuous

omit [CompleteSpace V] in
theorem neg_sub_continuous {p q : J → StrongDual ℝ V} (hp : Continuous p) (hq : Continuous q) :
    Continuous (fun t => -p t - q t) := hp.neg.sub hq

omit [CompleteSpace V] in
theorem subtract_indicator_memLp {q : ℝ → StrongDual ℝ V} (hq : Continuous q)
    (a b h : ℝ) (c : StrongDual ℝ V) :
    MemLp (fun t => q t - (Ioo 0 h).indicator (fun _ => c) t) 2 (volume.restrict (Icc a b)) :=
  (Galerkin.continuous_memLp_two (a := a) (b := b) (E := StrongDual ℝ V)
    (u := q) hq.continuousOn).sub ((memLp_const c).indicator measurableSet_Ioo.nullMeasurableSet)

end NavierStokes.Energy

namespace NavierStokes.Domain

variable {d : ℕ} (D : Domain d) (hd : d = 2 ∨ d = 3)

/-- The flux as a bounded bilinear operator on L⁴. -/
def fluxBilinear : D.VelocityFour →L[ℝ] D.Drift := by
  refine Energy.fluxOperator (X := D.VelocityFour) (V := D.VGraph) D.fluxDual ?_ ?_ ?_ ?_
    (d : ℝ) D.fluxDual_le
  · intro a b c
    apply ContinuousLinearMap.ext
    intro v
    simp only [D.fluxDual_apply, map_add, add_apply, neg_add]
  · intro r a b
    apply ContinuousLinearMap.ext
    intro v
    simp only [D.fluxDual_apply, map_smul, smul_apply, smul_neg]
  · intro a b c
    apply ContinuousLinearMap.ext
    intro v
    simp only [D.fluxDual_apply, map_add, add_apply, neg_add]
  · intro r a b
    apply ContinuousLinearMap.ext
    intro v
    simp only [D.fluxDual_apply, map_smul, smul_apply, smul_neg]

theorem fluxBilinear_apply (a b : D.VelocityFour) :
    D.fluxBilinear a b = D.fluxDual a b := rfl

def crossFlux : D.VelocityFour →L[ℝ] D.Drift :=
  Energy.crossOperator (X := D.VelocityFour) (E := D.VDual) D.fluxBilinear

def liftDrift (a : D.gradientGraph (Point d)) : D.Drift :=
  D.crossFlux (D.fourEmbed (Point d) hd a)

theorem continuous_liftDrift : Continuous (D.liftDrift hd) :=
  D.crossFlux.continuous.comp (D.fourEmbed (Point d) hd).continuous

theorem liftDrift_apply (a : D.gradientGraph (Point d)) (X : D.VelocityFour) :
    D.liftDrift hd a X = -D.fluxDual (D.fourEmbed (Point d) hd a) X -
      D.fluxDual X (D.fourEmbed (Point d) hd a) := rfl

def laplacePart (a : D.gradientGraph (Point d)) : D.VDual :=
  Energy.laplaceLoad (V := D.VGraph) (G := D.Derivs (Point d)) D.graphDerivative a.val.snd

theorem laplacePart_apply (a : D.gradientGraph (Point d)) (v : D.VGraph) :
    D.laplacePart a v = ⟪v.val.snd,a.val.snd⟫ := by
  rw [laplacePart,Energy.laplaceLoad_apply]
  rfl

set_option maxHeartbeats 550000 in
theorem laplacePart_continuous : Continuous D.laplacePart := by
  have hg : Continuous (fun a : D.gradientGraph (Point d) => a.val.snd) :=
    (WithLp.continuous_snd _ _ _).comp continuous_subtype_val
  have h := Energy.laplaceLoad_continuous (V := D.VGraph) (G := D.Derivs (Point d))
    D.graphDerivative
  have H := h.comp hg
  unfold laplacePart
  exact H

def convectionPart (a : D.gradientGraph (Point d)) : D.VDual :=
  D.fluxDual (D.fourEmbed (Point d) hd a) (D.fourEmbed (Point d) hd a)

theorem convectionPart_continuous : Continuous (D.convectionPart hd) := by
  rw [continuous_iff_continuousAt]
  intro a
  have h := (D.fourEmbed (Point d) hd).continuous.tendsto a
  exact D.fluxDual_tendsto h h

/-- The fixed residual from viscosity and convection. -/
def stationaryLoad (a : D.gradientGraph (Point d)) : D.VDual :=
  -D.laplacePart a - D.convectionPart hd a

theorem stationaryLoad_apply (a : D.gradientGraph (Point d)) (v : D.VGraph) :
    D.stationaryLoad hd a v = -⟪v.val.snd,a.val.snd⟫ -
      D.fluxDual (D.fourEmbed (Point d) hd a) (D.fourEmbed (Point d) hd a) v := by
  rw [stationaryLoad,sub_apply,neg_apply,D.laplacePart_apply,convectionPart]

set_option maxHeartbeats 550000 in
theorem continuous_stationaryLoad : Continuous (D.stationaryLoad hd) := by
  have H := Energy.neg_sub_continuous (J := D.gradientGraph (Point d)) (V := D.VGraph)
    (p := D.laplacePart) (q := D.convectionPart hd)
    D.laplacePart_continuous (D.convectionPart_continuous hd)
  unfold stationaryLoad
  exact H

variable (w : D.VGraph) (y : D.gradientGraph (Point d)) (h : ℝ)

def rampDrift (t : ℝ) : D.Drift :=
  D.liftDrift hd (D.liftGraph w y h t)

def rampLoad (t : ℝ) : D.VDual :=
  D.stationaryLoad hd (D.liftGraph w y h t) - D.load (Pressure.liftSpeed w y h t)

theorem continuous_rampDrift : Continuous (D.rampDrift hd w y h) :=
  (D.continuous_liftDrift hd).comp (D.continuous_liftGraph w y h)

theorem rampLoad_memLp (a b : ℝ) :
    MemLp (D.rampLoad hd w y h) 2 (volume.restrict (Icc a b)) := by
  have he : (fun t => D.load (Pressure.liftSpeed w y h t)) =
      (Ioo 0 h).indicator (fun _ => D.load (h⁻¹ • (y.val.fst - D.VEmbed w))) := by
    funext t
    by_cases ht : t ∈ Ioo 0 h
    · rw [Pressure.liftSpeed, indicator_of_mem ht, indicator_of_mem ht]
    · rw [Pressure.liftSpeed, indicator_of_notMem ht, indicator_of_notMem ht]
      apply ContinuousLinearMap.ext
      intro v
      rw [load_apply,inner_zero_left,zero_apply]
  have hm := Energy.subtract_indicator_memLp (V := D.VGraph)
    (q := D.stationaryLoad hd ∘ D.liftGraph w y h)
    ((D.continuous_stationaryLoad hd).comp (D.continuous_liftGraph w y h)) a b h
      (D.load (h⁻¹ • (y.val.fst - D.VEmbed w)))
  rw [← he] at hm
  exact hm

end NavierStokes.Domain
