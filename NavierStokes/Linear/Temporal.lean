module

public import NavierStokes.Linear.Rescale
public import NavierStokes.Energy.PhysicalStage
public import NavierStokes.Stokes.FiniteEstimate
import Mathlib.Tactic.Abel

/-!
# Smooth elliptic loads on the open time interval

The Stokes equation holds at every interior time. The unit mass term
included in the abstract form is removed for the physical equation.
-/

@[expose] public section

open Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section

namespace NavierStokes.Linear

open Stokes

variable {V H : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {i : V →L[ℝ] H} {a b : ℝ} {x : V} {B : ℝ → V →L[ℝ] H}
    {w : ℝ → V} {d : ℝ → H}

def load (i : V →L[ℝ] H) (B : ℝ → V →L[ℝ] H) (w : ℝ → V) : ℝ → H :=
  fun t => B t (w t) - deriv (i ∘ w) t - i (w t)

theorem Solution.smooth_load (h : Solution i B a b x 0 w d)
    (hc : IsCompactOperator i) (hi : Function.Injective i) (hB : ContDiff ℝ ∞ B) :
    ContDiffOn ℝ ∞ (load i B w) (Ioo a b) := by
  have hw := h.time_smooth hc hi hB
  have hv := i.contDiff.comp_contDiffOn hw
  exact ((hB.contDiffOn.clm_apply hw).sub
    (hv.deriv_of_isOpen isOpen_Ioo (m := ∞) (by simp))).sub hv

theorem Solution.elliptic (h : Solution i B a b x 0 w d)
    (hc : IsCompactOperator i) (hi : Function.Injective i) (hB : ContDiff ℝ ∞ B)
    {t : ℝ} (ht : t ∈ Ioo a b) (z : V) :
    ⟪z,w t⟫ - ⟪i z,i (w t)⟫ = ⟪i z,load i B w t⟫ := by
  have hw := (h.time_smooth hc hi hB).continuousOn
  have hg := (h.smooth_load hc hi hB).continuousOn
  have he : EqOn (fun r => ⟪z,w r⟫ - ⟪i z,i (w r)⟫)
      (fun r => ⟪i z,load i B w r⟫) (Ioo a b) := by
    apply Measure.eqOn_of_ae_eq (μ := volume) _
      ((continuousOn_const.inner (𝕜 := ℝ) hw).sub
        (continuousOn_const.inner (𝕜 := ℝ) (i.continuous.comp_continuousOn hw)))
      (continuousOn_const.inner (𝕜 := ℝ) hg) (by rw [isOpen_Ioo.interior_eq]; exact subset_closure)
    filter_upwards [h.strong.equation,h.strong.derivative (ht.1.trans ht.2).le] with r hr hd
    have hu := hr z
    rw [rhs,Pi.zero_apply,zero_add] at hu
    rw [load,inner_sub_right,inner_sub_right,hd.deriv,← hu,add_sub_cancel_right]
    rfl
  exact he ht

end NavierStokes.Linear

namespace NavierStokes.Domain

open Linear

variable {n : ℕ} {D : Domain n} {a b t : ℝ} {x : D.VGraph}
    {B : ℝ → HilbertMap D.VGraph D.Velocity} {w : ℝ → D.VGraph} {d : D.Path}

theorem linear_load_test
    (h : Linear.Solution (V := D.VGraph) (H := D.Velocity) D.massInclusion B a b x 0 w d)
    (hB : ContDiff ℝ ∞ B) (ht : t ∈ Ioo a b) (z : D.VGraph) :
    ⟪z.val.snd,(w t).val.snd⟫ = ⟪D.massInclusion z,Linear.load D.massInclusion B w t⟫ := by
  have he := h.elliptic D.massInclusion_compact D.massInclusion_injective hB ht z
  rw [D.VGraph_inner] at he
  exact (add_sub_cancel_left _ _).symm.trans he

theorem linear_load_stokes [NeZero n]
    (h : Linear.Solution (V := D.VGraph) (H := D.Velocity) D.massInclusion B a b x 0 w d)
    (hB : ContDiff ℝ ∞ B) (ht : t ∈ Ioo a b) :
    (D.stokesSolve (Linear.load D.massInclusion B w t)).1 = D.vToDirichlet (w t) := by
  apply D.stokesSolve_of_test
  intro z
  rw [real_inner_comm z.val.snd,linear_load_test h hB ht,real_inner_comm]
  rfl

end NavierStokes.Domain
