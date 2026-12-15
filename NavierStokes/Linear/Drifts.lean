module

public import NavierStokes.Linear.Columns
public import NavierStokes.Linear.Duality

/-!
# Divergence-form drift and its adjoint for smooth backgrounds

The forward map is minus the divergence of the symmetrized tensor
product. The backward map contracts the symmetrized gradient with the
field. Both include the mass correction for the graph inner product.
-/

@[expose] public section

open Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section

namespace NavierStokes.Linear

open Domain Domain.High Stress

variable {d : ℕ} (D : Domain d)

section

variable {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]

def joinRows (P : Fin d → Y →L[ℝ] Z) (A : Fin d → X →L[ℝ] Y) : X →L[ℝ] Z :=
  ∑ i, P i ∘L A i

theorem joinRows_apply (P : Fin d → Y →L[ℝ] Z) (A : Fin d → X →L[ℝ] Y) (x : X) :
    joinRows P A x = ∑ i, P i (A i x) := by rw [joinRows,_root_.sum_apply]; rfl

theorem joinRows_smooth (P : Fin d → Y →L[ℝ] Z) {A : ℝ → Fin d → X →L[ℝ] Y}
    (h : ∀ i, ContDiff ℝ ∞ fun t => A t i) :
    ContDiff ℝ ∞ (fun t => joinRows P (A t)) :=
  ContDiff.sum (f := fun i t => P i ∘L A t i) fun i _ => contDiff_const.clm_comp (h i)

end

theorem joined_component (A : Fin d → D.VGraph →L[ℝ] D.Bulk ℝ) (v : D.VGraph) (i : Fin d) :
    D.componentBulk i (joinRows D.axisBulk A v) = A i v := by
  rw [joinRows_apply,map_sum]
  simp [D.component_axisBulk]

namespace Background

variable (B : Background d)

def divRow (t : ℝ) (i : Fin d) : D.VGraph →L[ℝ] D.Bulk ℝ :=
  ∑ j, (productDeriv D (B.col j t) i j + productDeriv D (B.col i t) j j)

def symRow (t : ℝ) (i : Fin d) : D.VGraph →L[ℝ] D.Bulk ℝ :=
  ∑ j, ((coeffL2 D (B.col j t) ∘L gradL D i j) + (coeffL2 D (B.col j t) ∘L gradL D j i))

def forward (t : ℝ) : HilbertMap D.VGraph D.Velocity :=
  D.massInclusion - joinRows D.axisBulk (B.divRow D t)

def backward (t : ℝ) : HilbertMap D.VGraph D.Velocity :=
  D.massInclusion + joinRows D.axisBulk (B.symRow D t)

theorem prod_smooth (r i j : Fin d) :
    ContDiff ℝ ∞ (fun t => productDeriv D (B.col r t) i j) := by
  have h₁ := smooth_multiplier D (f := B.col r) (B.col_smooth r)
  have h₂ := smooth_multiplier D (f := fun t => Smooth.D (axis j) (B.col r t))
    (B.partial_smooth r j)
  exact (h₁.clm_comp contDiff_const).add (h₂.clm_comp contDiff_const)

theorem divRow_smooth (i : Fin d) : ContDiff ℝ ∞ (fun t => B.divRow D t i) := by
  unfold divRow
  apply ContDiff.sum
  intro j _
  exact (B.prod_smooth D j i j).add (B.prod_smooth D i j j)

theorem symRow_smooth (i : Fin d) : ContDiff ℝ ∞ (fun t => B.symRow D t i) := by
  unfold symRow
  apply ContDiff.sum
  intro j _
  have h := smooth_multiplier D (f := B.col j) (B.col_smooth j)
  exact (h.clm_comp contDiff_const).add (h.clm_comp contDiff_const)

theorem forward_smooth : ContDiff ℝ ∞ (B.forward D) :=
  contDiff_const.sub (joinRows_smooth D.axisBulk (A := B.divRow D) (B.divRow_smooth D))

theorem backward_smooth : ContDiff ℝ ∞ (B.backward D) :=
  contDiff_const.add (joinRows_smooth D.axisBulk (A := B.symRow D) (B.symRow_smooth D))

theorem forward_component (t : ℝ) (y : D.VGraph) (i : Fin d) :
    D.componentBulk i (B.forward D t y) = valL D i y -
      ∑ j, (productDeriv D (B.col j t) i j y + productDeriv D (B.col i t) j j y) := by
  rw [forward,_root_.sub_apply,map_sub,joined_component,divRow,_root_.sum_apply]
  rfl

theorem backward_component (t : ℝ) (y : D.VGraph) (i : Fin d) :
    D.componentBulk i (B.backward D t y) = valL D i y +
      ∑ j, (coeffL2 D (B.col j t) (gradL D i j y) + coeffL2 D (B.col j t) (gradL D j i y)) := by
  rw [backward,_root_.add_apply,map_add,joined_component,symRow,_root_.sum_apply]
  rfl

end Background

end NavierStokes.Linear
