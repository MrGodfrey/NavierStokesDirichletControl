module

public import NavierStokes.Three.ExteriorForce
import Mathlib.Tactic.Ring

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace Distributions ContDiff
noncomputable section

namespace NavierStokes.Three

open Domain Stress Stress.External Stress.External.Rigid

variable {D : Domain 3} {Q : Set (Point 3)} {ι J : Type}


abbrev Moment := StrongDual ℝ (Point 3)

/-- At a rotationally symmetric wall, p is normalized by p₂ = 1.
At a wall without a tangent generator we use p = 0. -/
structure AxisData (D : Domain 3) where
  p : Point 3
  tangent : p ∈ tangentMotions D field
  rate : p = 0 ∨ p 2 = 1
  spans : ∀ q ∈ tangentMotions D field, ∃ a : ℝ, q = a • p

namespace AxisData

theorem exists_data (D : Domain 3) : Nonempty (AxisData D) := by
  by_cases h : Rigid.tangent D = ⊥
  · refine ⟨⟨0,(Rigid.tangent D).zero_mem,Or.inl rfl,?_⟩⟩
    intro q hq
    have hz : q ∈ Rigid.tangent D := hq
    rw [h,Submodule.mem_bot] at hz
    exact ⟨0,by rw [hz,zero_smul]⟩
  obtain ⟨p,⟨hp,hs⟩,_⟩ := generator D h
  exact ⟨⟨p.val,p.property,Or.inr hp,fun q hq =>
    ⟨Rigid.rate D ⟨q,hq⟩,congrArg Subtype.val (hs ⟨q,hq⟩)⟩⟩⟩

variable (P : AxisData D)

def proj : Moment →L[ℝ] Moment :=
  (ContinuousLinearMap.apply ℝ ℝ P.p).smulRight (EuclideanSpace.proj 2)

theorem proj_apply (w : Moment) (q : Point 3) : P.proj w q = w P.p * q 2 := rfl

theorem proj_id (w : Moment) : P.proj w P.p = w P.p := by
  rw [proj_apply]
  rcases P.rate with h|h
  · rw [h,map_zero,zero_mul]
  · rw [h,mul_one]

theorem proj_zero (w : momentSpace D field) : P.proj w.val = 0 := by
  ext q
  rw [proj_apply,w.property _ P.tangent,zero_mul]
  rfl

theorem mem (w : Moment) (h : w P.p = 0) : w ∈ momentSpace D field := by
  intro q hq
  obtain ⟨a,rfl⟩ := P.spans q hq
  rw [map_smul,h,smul_zero]

def scale (δ : ℝ) : Moment →L[ℝ] Moment :=
  δ • ContinuousLinearMap.id ℝ Moment + (1-δ) • P.proj

def restore (δ : ℝ) : Moment →L[ℝ] Moment :=
  ContinuousLinearMap.id ℝ Moment + (δ-1) • P.proj

theorem restore_scale (δ : ℝ) (w : Moment) : P.restore δ (P.scale δ w) = δ • w := by
  ext q
  simp only [restore,scale,add_apply,smul_apply,
    ContinuousLinearMap.id_apply,proj_apply,smul_eq_mul]
  rcases P.rate with h|h
  · simp [h]
  · rw [h];ring

end AxisData

namespace Exterior

variable (M : Exterior D Q ι) (T : D.TubeWidth) (P : AxisData D)

def leftColumn (i : ι) : Moment :=
  (M.mode i).leading.val + P.proj ((M.mode i).moment T (M.n i))

def rightColumn (i : ι) : Moment :=
  (M.mode i).moment T (M.n i) - P.proj ((M.mode i).moment T (M.n i))

theorem restore_column (δ : ℝ) (i : ι) :
    P.restore δ (M.leftColumn T P i + δ • M.rightColumn T P i) =
      M.profileMoment T δ i := by
  let w := (M.mode i).moment T (M.n i)
  have hq : P.proj (P.proj w) = P.proj w := by
    apply ContinuousLinearMap.ext
    intro q
    rw [P.proj_apply,P.proj_id,P.proj_apply]
  simp only [AxisData.restore,add_apply,smul_apply,
    ContinuousLinearMap.id_apply,leftColumn,rightColumn,profileMoment,map_add,map_sub,map_smul,
    P.proj_zero,show P.proj (P.proj ((M.mode i).moment T (M.n i))) = _ from hq]
  module

end Exterior

end NavierStokes.Three
