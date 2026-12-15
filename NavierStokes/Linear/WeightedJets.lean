module

public import NavierStokes.Linear.WeightedRepresent
public import NavierStokes.Linear.WeightedDrift

/-!
# Sobolev representatives of velocity, pressure and their rates
-/

@[expose] public section

open Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section

namespace NavierStokes.Linear

open Domain Strong

variable {d : ℕ} [NeZero d] {D : Domain d} {B : Background d} {l t : ℝ}
    {x : D.VGraph} {w : ℝ → D.VGraph} {e : D.Path}

namespace Jets

def liftU (D : Domain d) : D.Velocity →L[ℝ] D.vectorSobolev 2 :=
  D.stokesVelocityLift 0 ∘L D.vectorSobolev0

def liftP (D : Domain d) : D.Velocity →L[ℝ] D.sobolev 1 :=
  D.stokesPressureLift 0 ∘L D.vectorSobolev0

def ofForces (f : D.Path) (F₁ : ℝ → D.vectorSobolev 1) (F₂ : ℝ → D.vectorSobolev 2) :
    Jets D where
  u := D.stokesVelocityLift 1 ∘ F₁
  p := D.stokesPressureLift 2 ∘ F₂
  ut := liftU D ∘ deriv f
  pt := liftP D ∘ deriv f

theorem liftU_embed (f : D.Velocity) :
    D.vectorSobolevEmbed 2 (liftU D f) = (D.stokesSolve f).1.val.fst := by
  unfold liftU
  rw [ContinuousLinearMap.comp_apply,D.stokesVelocityLift_apply,D.vectorSobolev0_apply]

theorem liftP_embed (f : D.Velocity) :
    D.sobolevEmbed 1 (liftP D f) = (D.stokesSolve f).2 := by
  unfold liftP
  rw [ContinuousLinearMap.comp_apply,D.stokesPressureLift_apply,D.vectorSobolev0_apply]

theorem ofForces_spec (hd : d = 2 ∨ d = 3)
    (hw : Linear.Solution (V := D.VGraph) (H := D.Velocity)
      D.massInclusion (B.backward D) 0 l x 0 w e)
    {F₁ : ℝ → D.vectorSobolev 1} {F₂ : ℝ → D.vectorSobolev 2}
    (h₁ : ContinuousOn F₁ (Ioo 0 l)) (h₂ : ContinuousOn F₂ (Ioo 0 l))
    (he₁ : ∀ t ∈ Ioo 0 l, D.vectorSobolevEmbed 1 (F₁ t) = B.force D w t)
    (he₂ : ∀ t ∈ Ioo 0 l, D.vectorSobolevEmbed 2 (F₂ t) = B.force D w t) :
    (ofForces (B.force D w) F₁ F₂).Represents B w l := by
  obtain ⟨hu,hf⟩ := Background.orders hd hw
  have hf₀ : ContDiffOn ℝ ∞ (B.force D w) (Ioo 0 l) :=
    hw.smooth_load D.massInclusion_compact D.massInclusion_injective (B.backward_smooth D)
  have hc := (hf₀.deriv_of_isOpen isOpen_Ioo (m := ∞) (by simp)).continuousOn
  refine ⟨(D.stokesVelocityLift 1).continuous.comp_continuousOn h₁,
    (D.stokesPressureLift 2).continuous.comp_continuousOn h₂,
    (liftU D).continuous.comp_continuousOn hc,(liftP D).continuous.comp_continuousOn hc,
    fun t ht => ?_,fun t ht => ?_,fun t ht => ?_,fun t ht => ?_⟩
  · simp only [ofForces,Function.comp_apply,D.stokesVelocityLift_apply,he₁ t ht,
      Background.force_velocity hw ht]
    rfl
  · simp only [ofForces,Function.comp_apply,D.stokesPressureLift_apply,he₂ t ht]
    exact (pressureField_ae hf ht).symm
  · simp only [ofForces,Function.comp_apply,liftU_embed,Background.force_velocity_rate hw ht]
    exact field_time_ae isOpen_Ioo hu ht
  · simp only [ofForces,Function.comp_apply,liftP_embed]
    exact pressureField_time_ae isOpen_Ioo hf ht
      ((hf₀.differentiableOn (by simp)).differentiableAt (isOpen_Ioo.mem_nhds ht))

theorem Represents.energy_cont {J : Jets D} (h : Represents J B w l) :
    ContinuousOn J.energy (Ioo 0 l) :=
  (((h.u_cont.norm.pow 2).add (h.p_cont.norm.pow 2)).add
    (h.ut_cont.norm.pow 2)).add (h.pt_cont.norm.pow 2)

end Jets

end NavierStokes.Linear
