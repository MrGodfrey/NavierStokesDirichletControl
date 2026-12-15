module

public import NavierStokes.BoundaryLocal.DriftRow

/-! # Simultaneous gain of one Sobolev order for the drift and its transpose -/

@[expose] public section

open Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology ContDiff

noncomputable section

namespace NavierStokes.Linear

open Domain Domain.High

variable {d : ℕ} (D : Domain d) (k : ℕ)

def DriftLift (B : ℝ → HilbertMap D.VGraph D.Velocity) : Prop :=
  ∃ A : ℝ → D.vectorSobolev (k+2) →L[ℝ] D.vectorSobolev (k+1), ContDiff ℝ ∞ A ∧
    ∀ t u v, D.vectorSobolevEmbed (k+2) u = D.massInclusion v →
      D.vectorSobolevEmbed (k+1) (A t u) = B t v - D.massInclusion v

theorem DriftLift.of_rows {B : ℝ → HilbertMap D.VGraph D.Velocity}
    (h : ∀ i, RowLift D k (fun t v => D.componentBulk i (B t v - D.massInclusion v))) :
    DriftLift D k B := by
  choose L hL he using h
  let J := ContinuousLinearMap.single ℝ (fun _ : Fin d => ↥(D.sobolev (k+1)))
  refine ⟨fun t => joinRows J (fun i => L i t),
    joinRows_smooth J (A := fun t i => L i t) hL,fun t u v hu => ?_⟩
  apply D.velocity_ext
  intro i
  refine Eq.trans ?_ (he i t u v hu)
  simp only [D.component_vectorSobolevEmbed,joinRows_apply]
  simp [J,Finset.sum_apply,Pi.single_apply]

namespace Background

variable (B : Background d)

theorem forward_lift (hd : d = 2 ∨ d = 3) : DriftLift D k (B.forward D) := by
  apply DriftLift.of_rows
  intro i
  simp only [map_sub,B.forward_component,show ∀ v, D.componentBulk i (D.massInclusion v)
    = valL D i v from fun _ => rfl,sub_sub_cancel_left]
  exact (RowLift.sum fun j => (RowLift.product D k hd B j i j).add
    (RowLift.product D k hd B i j j)).neg

theorem backward_lift (hd : d = 2 ∨ d = 3) : DriftLift D k (B.backward D) := by
  apply DriftLift.of_rows
  intro i
  simp only [map_sub,B.backward_component,show ∀ v, D.componentBulk i (D.massInclusion v)
    = valL D i v from fun _ => rfl,add_sub_cancel_left]
  exact RowLift.sum fun j => (RowLift.grad D k hd (a := B.col j) (B.col_smooth j) i j).add
    (RowLift.grad D k hd (a := B.col j) (B.col_smooth j) j i)

end Background

end NavierStokes.Linear
