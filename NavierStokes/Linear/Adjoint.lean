module

public import NavierStokes.Linear.Drifts
import Mathlib.Tactic.Abel

/-!
# Cancellation of the divergence-form drift with the reflected adjoint
-/

@[expose] public section

open Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section

namespace NavierStokes.Linear.Background

open Domain Domain.High

variable {d : ℕ} (D : Domain d) (B : Background d)

theorem forward_pair [NeZero d] (t : ℝ) (v z : D.VGraph) :
    ⟪D.massInclusion z,B.forward D t v⟫ =
      ⟪D.massInclusion z,D.massInclusion v⟫ +
        ∑ i, ∑ j, (⟪valL D i v,coeffL2 D (B.col j t) (gradL D i j z)⟫ +
          ⟪valL D j v,coeffL2 D (B.col i t) (gradL D i j z)⟫) := by
  rw [D.velocity_inner_components,D.velocity_inner_components,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [B.forward_component]
  change ⟪valL D i z,_⟫ = ⟪valL D i z,valL D i v⟫ + _
  rw [inner_sub_right,inner_sum,sub_eq_add_neg,← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [inner_add_right,product_ibp,product_ibp,neg_add,neg_neg,neg_neg]

theorem backward_pair (t : ℝ) (v z : D.VGraph) :
    ⟪D.massInclusion v,B.backward D t z⟫ =
      ⟪D.massInclusion v,D.massInclusion z⟫ +
        ∑ i, ∑ j, (⟪valL D i v,coeffL2 D (B.col j t) (gradL D i j z)⟫ +
          ⟪valL D i v,coeffL2 D (B.col j t) (gradL D j i z)⟫) := by
  rw [D.velocity_inner_components,D.velocity_inner_components,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [B.backward_component,inner_add_right,inner_sum]
  simp only [inner_add_right]
  rfl

theorem adjoint [NeZero d] (t : ℝ) (v z : D.VGraph) :
    ⟪D.massInclusion z,B.forward D t v⟫ = ⟪D.massInclusion v,B.backward D t z⟫ := by
  rw [B.forward_pair,B.backward_pair,real_inner_comm (D.massInclusion v)]
  simp only [Finset.sum_add_distrib]
  congr 2
  rw [Finset.sum_comm]

def reversed (a b t : ℝ) : HilbertMap D.VGraph D.Velocity :=
  B.backward D (reflect a b t)

theorem reversed_smooth (a b : ℝ) : ContDiff ℝ ∞ (B.reversed D a b) :=
  (B.backward_smooth D).comp (contDiff_const.sub contDiff_id)

theorem dual [NeZero d] (a b : ℝ) :
    Dual (V := D.VGraph) (H := D.Velocity) D.massInclusion a b (B.forward D) (B.reversed D a b) := by
  intro t _ v z
  rw [reversed,reflect_twice,B.adjoint]

end NavierStokes.Linear.Background
