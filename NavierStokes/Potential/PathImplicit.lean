module

public import NavierStokes.Potential.PathPrimitive
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft

/-!
# Smooth dependence for continuous solutions of an integral equation

No open neighbourhood of the closed-domain path space is required.
The chain rule for a differentiable left factor with invertible derivative
first supplies the derivative of the solution on the parameter set.
-/

@[expose] public section

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace NavierStokes.Potential

variable {P E : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

theorem implicit_on {S : Set P} {T : Set E} {F : E → E} {A : E → E →L[ℝ] E}
    {g : P → E} {L : P →L[ℝ] E}
    (hF : ∀ y ∈ T, HasFDerivWithinAt F (A y) T y)
    (hs : ContDiffOn ℝ ∞ A T) (hi : ∀ y ∈ T, (A y).IsInvertible)
    (hg : ContinuousOn g S) (hm : MapsTo g S T) (he : EqOn (F ∘ g) L S) :
    ContDiffOn ℝ ∞ g S := by
  let B := fun x => (A (g x)).inverse.comp L
  have hd x (hx : x ∈ S) : HasFDerivWithinAt g (B x) S x :=
    HasFDerivWithinAt.of_comp_of_leftInverse ((hg x hx).tendsto_nhdsWithin hm)
      (hF _ (hm hx)) L.hasFDerivAt.hasFDerivWithinAt (he.eventuallyEq_of_mem self_mem_nhdsWithin)
      (fun z => (hi _ (hm hx)).inverse_apply_self z) hx
  rw [contDiffOn_infty]
  intro n
  induction n with
  | zero => exact contDiffOn_zero.mpr hg
  | succ n ih =>
    rw [Nat.cast_succ,contDiffOn_succ_iff_hasFDerivWithinAt (by simp)]
    intro x hx
    rw [insert_eq_of_mem hx]
    refine ⟨S,self_mem_nhdsWithin,by simp,B,hd,?_⟩
    have hinv : ContDiffOn ℝ n (fun x => (A (g x)).inverse) S := by
      intro y hy
      exact (hi _ (hm hy)).contDiffAt_map_inverse.comp_contDiffWithinAt y
        (((hs.of_le (by simp)).comp ih hm) y hy)
    exact hinv.clm_comp contDiffOn_const

theorem pathLinear_smooth :
    ContDiff ℝ ∞ (pathLinear (E := E)) := by
  have h := ContinuousLinearMap.contDiff (𝕜 := ℝ) (n := ∞)
    (E := UnitPath (E →L[ℝ] E)) (F := UnitPath E →L[ℝ] UnitPath E) pathMul
  exact contDiff_const.sub (contDiff_const.clm_comp h)

end NavierStokes.Potential

namespace NavierStokes.Domain

open Potential

variable {P E : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {d : ℕ} {D : Domain d}

theorem path_implicit {S : Set P} {V : E × Point d → E × Point d}
    {g : P → UnitPath (E × Point d)} {L : P →L[ℝ] UnitPath (E × Point d)}
    (hv : ContDiffOn ℝ ∞ V (D.closedTube E))
    (hg : ContinuousOn g S) (hm : MapsTo g S (D.tracks E))
    (he : ∀ x ∈ S, g x - pathPrimitive (pathMap V (g x)) = L x) :
    ContDiffOn ℝ ∞ g S := by
  let F := fun y => y - pathPrimitive (pathMap V y)
  let A := fun y => pathLinear (pathMap (fderivWithin ℝ V (D.closedTube E)) y)
  refine implicit_on (F := F) (A := A) ?_ ?_ (fun _ _ => pathLinear_invertible _) hg hm he
  · intro y hy
    have hd := pathMap_derivative hv hy
    exact (hasFDerivWithinAt_id _ _).sub
      ((pathPrimitive (E := E × Point d)).hasFDerivAt.comp_hasFDerivWithinAt y hd)
  exact pathLinear_smooth.comp_contDiffOn (pathMap_smooth
    (hv.fderivWithin D.uniqueDiffOn_closedTube (by simp)))

end NavierStokes.Domain
