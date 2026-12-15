module

public import NavierStokes.Remainder.Classical
public import NavierStokes.Remainder.Combine
public import NavierStokes.Potential.MotionLift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Exact cancellation of a prescribed residual with homogeneous Dirichlet correction -/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ContDiff RealInnerProductSpace
noncomputable section

namespace NavierStokes.Remainder

open Domain Strong Linear

variable {d : ℕ} {D : Domain d} {G : Background d} {a b s t δ C H M : ℝ}
    {v : D.VGraph} {W : Point d → Point d} {hd : d = 2 ∨ d = 3}
    {N : D.VGraph →L[ℝ] D.Velocity →L[ℝ] D.Velocity}


open Pressure

variable [NeZero d] {p : ℝ → Point d → ℝ} {f R : D.Path} {x y : D.VGraph}
    {w : ℝ → D.VGraph} {r g : D.Path}

set_option maxHeartbeats 550000 in
theorem SmoothBalance.correct
    (h : SmoothBalance D G p (f+R) a b)
    (hw : ∀ t ∈ Icc a b, EqOn (G.slice t) 0 (frontier D.carrier))
    (hn : Advects D N) (hab : a ≤ b)
    (hx : ⇑(D.VEmbed x) =ᵐ[D.bulk] G.slice a)
    (hy : ⇑(D.VEmbed y) =ᵐ[D.bulk] G.slice b)
    (he : Evolution (V := D.VGraph) (H := D.Velocity) D.massInclusion N (G.forward D)
      a b 0 (-R) w r g) :
    ∃ u e l, Strong.Solution (V := D.VGraph) (H := D.Velocity) D.VEmbed N a b x f u e l ∧
      u b = y + w b := by
  have hu := h.solution hw hn hab (represents_of_velocity (G.slice_smooth a) hx)
  have hl : ∀ᵐ t ∂timeMeasure a b,
      G.forward D t (w t) = D.VEmbed (w t) - N (regularPath D G (f+R) t) (g t) -
        N (w t) (forceLoad D G (f+R) t) := by
    filter_upwards [he.adjoint,ae_restrict_mem measurableSet_Ioo] with t hq ht
    have hm := Ioo_subset_Icc_self ht
    exact forward_exact hn (h.solenoidal _ hm) (h.rep hw hm) rfl hq
  refine ⟨_,_,_,Evolution.combine (V := D.VGraph) (H := D.Velocity) hu he hl,?_⟩
  rw [Pi.add_apply,h.eq hw (right_mem_Icc.mpr hab) (represents_of_velocity (G.slice_smooth b) hy)]

variable {U : ℝ → Point d → Point d} {F L : NavierStokes.Force d}

omit [NeZero d] in
theorem smooth_balance (hU : ContDiff ℝ ∞ (Function.uncurry U))
    (hp : ∀ t ∈ Icc a b, ContDiff ℝ ∞ (p t)) (hf : Continuous F) (hr : Continuous L)
    (hu : ∀ t ∈ Icc a b, ∀ x ∈ D.carrier, Piola.div (U t) x = 0)
    (he : ∀ t ∈ Icc a b, ∀ x ∈ D.carrier, D.pointNS U p t x = F (t,x) + L (t,x)) :
    SmoothBalance D ⟨Function.uncurry U,hU⟩ p (bodySlice D hf + bodySlice D hr) a b := by
  refine ⟨hp,fun t ht => SmoothSolenoidal.of_piola
    ((hU.comp (contDiff_const.prodMk contDiff_id)).contDiffOn) (hu t ht),
    (bodySlice_continuous D hf).add (bodySlice_continuous D hr),fun t ht => ?_⟩
  rw [Pi.add_apply]
  refine ((Lp.coeFn_add _ _).trans ((bodySlice_ae D hf t).add (bodySlice_ae D hr t))).trans ?_
  filter_upwards [ae_restrict_mem D.isOpen.measurableSet] with x hx
  exact (he t ht x hx).symm

end NavierStokes.Remainder
