module

public import NavierStokes.Stokes.FiniteWeight
public import NavierStokes.Stokes.NormalColumn

/-! # One extra order of convergence in the dual of the Dirichlet test space -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter NavierStokes.Stress
open scoped ContDiff Topology

namespace NavierStokes.Domain.Motion

open High

variable {d : ℕ} {D : Domain d} {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  (M : D.Motion P)

def weightedColumn (i : Fin d) (a : Weight P d) (g : Coeff d) (p : P) : D.StokesX →L[ℝ] ℝ :=
  D.columnLoad i (M.weighted a g p)

theorem weightedColumn_smooth (i : Fin d) (a : Weight P d) (g : Coeff d) :
    ContDiff ℝ ∞ (M.weightedColumn i a g) :=
  (D.columnLoad i).contDiff.comp (M.weighted_smooth a g)

set_option synthInstance.maxHeartbeats 85000 in
theorem weightedColumn_derivative (i : Fin d) (a : Weight P d) (g : Coeff d) (p v : P) :
    fderiv ℝ (M.weightedColumn i a g) p v = M.weightedColumn i (a.diff v) g p +
      ∑ j, M.weightedColumn i (M.chainWeight a v j) (Smooth.D (axis j) g) p := by
  have h := (D.columnLoad i).hasFDerivAt.comp p
    ((M.weighted_smooth a g).differentiable (by simp) p).hasFDerivAt
  change fderiv ℝ (D.columnLoad i ∘ M.weighted a g) p v = _
  rw [h.fderiv,ContinuousLinearMap.comp_apply,M.weighted_derivative,map_add,map_sum]
  rfl

variable [NeZero d] {g : ℕ → Coeff d} {k : ℕ}

theorem weightedColumn_top (i j : Fin d) (a : Weight P d) (h : D.WordLimit 0 g) :
    JetConverges 0 (fun m => M.weightedColumn i a (Smooth.D (axis j) (g m))) := by
  obtain ⟨b,u,hb,he⟩ := h.base
  have ha : ContDiff ℝ ∞ (a.val 0) := a.smooth.comp (contDiff_const.prodMk contDiff_id)
  obtain ⟨z,hz⟩ := D.weighted_column_limit i j ha (fun m => Smooth.regular (g m)) hb he
    (r := fun m => M.weighted a (Smooth.D (axis j) (g m)) 0)
    (fun m => M.weighted_zero a _)
  exact JetConverges.zero (fun m => (M.weightedColumn_smooth _ _ _).contDiffAt) hz

theorem weightedColumn_jets (i : Fin d) (a : Weight P d) (h : D.WordLimit k g) :
    JetConverges (k+1) (fun m => M.weightedColumn i a (g m)) := by
  induction k generalizing a g with
  | zero =>
    obtain ⟨z,hz⟩ := M.weighted_tendsto a h
    refine JetConverges.succ (fun m => (M.weightedColumn_smooth i a (g m)).contDiffAt)
      ⟨_,((D.columnLoad i).continuous.tendsto _).comp hz⟩ ?_
    intro v
    obtain ⟨y,hy⟩ := M.weighted_tendsto (a.diff v) h
    have h₁ : JetConverges 0 (fun m => M.weightedColumn i (a.diff v) (g m)) :=
      JetConverges.zero (fun m => (M.weightedColumn_smooth _ _ _).contDiffAt)
        (((D.columnLoad i).continuous.tendsto _).comp hy)
    have h₂ := JetConverges.sum (s := Finset.univ) (W := fun j m =>
      M.weightedColumn i (M.chainWeight a v j) (Smooth.D (axis j) (g m)))
      (fun j _ => M.weightedColumn_top i j _ h)
    exact (h₁.add h₂).congr fun m => Eventually.of_forall fun p =>
      (M.weightedColumn_derivative i a (g m) p v).symm
  | succ k ih =>
    obtain ⟨z,hz⟩ := M.weighted_tendsto a h
    refine JetConverges.succ (fun m => (M.weightedColumn_smooth i a (g m)).contDiffAt)
      ⟨_,((D.columnLoad i).continuous.tendsto _).comp hz⟩ ?_
    intro v
    have h₁ := ih (a.diff v) h.lower
    have h₂ := JetConverges.sum (s := Finset.univ) (W := fun j m =>
      M.weightedColumn i (M.chainWeight a v j) (Smooth.D (axis j) (g m)))
      (fun j _ => ih _ (h.diff j))
    exact (h₁.add h₂).congr fun m => Eventually.of_forall fun p =>
      (M.weightedColumn_derivative i a (g m) p v).symm

end NavierStokes.Domain.Motion
