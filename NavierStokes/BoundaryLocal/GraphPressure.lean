module

public import NavierStokes.BoundaryLocal.Stationary
public import NavierStokes.BoundaryLocal.TotalState
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # Recovery of the full pressure law and cancellation of the cutoff forcing -/

@[expose] public section

open Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section

namespace NavierStokes.Linear.Boundary

open Domain Strong

variable {d : ℕ} {D : Domain d} {G : Background d} {t a b : ℝ}
    {u v : D.Jet (Point d)} {r s f : D.Velocity} {p q : D.Bulk ℝ}

theorem MomentumAt.add_cut {c e : ℝ}
    (H : MomentumAt D G t u r p 0)
    (K : MomentumAt D G t v s q (-e • u.fst)) :
    MomentumAt D G t (c • u + v) (e • u.fst + c • r + s) (c • p + q) 0 := by
  intro z
  have h₁ := H z
  have h₂ := K z
  have hs : (c • u + v).snd = c • u.snd + v.snd := rfl
  rw [hs,inner_add_left,real_inner_smul_left,inner_add_left,real_inner_smul_left,map_add,map_smul]
  simp only [inner_sub_left,inner_add_left,real_inner_smul_left,inner_zero_left] at h₁ h₂ ⊢
  linarith only [congrArg (c * ·) h₁,h₂]

variable [NeZero d]

theorem momentum_of_solution {w : ℝ → D.VGraph} {x : D.VGraph} {e F : D.Path}
    (H : Solution D.massInclusion (G.forward D) a b x F w e)
    (hf : MemLp F 2 (timeMeasure a b)) :
    ∃ p : ℝ → D.Bulk ℝ, MemLp p 2 (timeMeasure a b) ∧
      ∀ᵐ t ∂timeMeasure a b, MomentumAt D G t (w t).val (e t) (p t) (F t) := by
  let g := rhs (G.forward D) F w - (D.massInclusion ∘ w) - e
  have hg : MemLp g 2 (timeMeasure a b) :=
    ((rhs_mem (G.forward_smooth D).continuous.continuousOn hf H.strong.continuous).sub
      ((Energy.Galerkin.continuous_memLp_two
        (D.massInclusion.continuous.comp_continuousOn H.strong.continuous)).mono_measure
          (Measure.restrict_mono Ioo_subset_Icc_self le_rfl))).sub H.strong.rate
  refine ⟨_,(D.stokesPressure ∘L D.stokesSolve).comp_memLp' hg,?_⟩
  filter_upwards [H.strong.equation] with t ht
  have hv : (D.stokesSolve (g t)).1 = D.vToDirichlet (w t) := by
    apply D.stokesSolve_of_test
    intro z
    have hw := ht z
    rw [D.VGraph_inner] at hw
    rw [real_inner_comm z.val.snd,real_inner_comm z.val.fst]
    change _ = ⟪D.massInclusion z,
      rhs (G.forward D) F w t - D.massInclusion (w t) - e t⟫
    rw [inner_sub_right,inner_sub_right,← hw]
    change _ = ⟪D.VEmbed z,D.VEmbed (w t)⟫ + _ + ⟪D.massInclusion z,e t⟫ -
      ⟪D.VEmbed z,D.VEmbed (w t)⟫ - ⟪D.massInclusion z,e t⟫
    abel
  have he : g t = F t - transport D G t (w t).val - e t := by
    simp only [g,Pi.sub_apply,Function.comp_apply,rhs,forward_eq]
    abel
  intro z
  have hh := D.stokesSolve_weak (g t) z
  rw [hv] at hh
  rw [← he]
  exact hh

end NavierStokes.Linear.Boundary
