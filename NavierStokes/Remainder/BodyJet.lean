module

public import NavierStokes.Remainder.SmoothSlice
public import NavierStokes.Pressure.LiftMomentum
public import NavierStokes.Products.Gradient
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The smooth background in the full gradient graph, allowing nonzero trace -/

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

def bodyJet (D : Domain d) (G : Background d) (t : ℝ) : D.gradientGraph (Point d) :=
  D.vectorSobolevJet 0 (bodySobolev D G.smooth 1 t)

theorem bodyJet_continuous (D : Domain d) (G : Background d) : Continuous (bodyJet D G) :=
  (D.vectorSobolevJet 0).continuous.comp (bodySobolev_smooth D G.smooth 1).continuous

theorem bodyJet_fst (D : Domain d) (G : Background d) (t : ℝ) :
    (bodyJet D G t).val.fst = bodySlice D G.smooth.continuous t := by
  rw [bodyJet,D.vectorSobolevJet_apply,bodySobolev_apply]

theorem graph_rep {q : D.gradientGraph (Point d)} (hW : ContDiff ℝ ∞ W)
    (he : ⇑q.val.fst =ᵐ[D.bulk] W) : D.Represents q.val W := by
  have hm (i : Fin d) := D.continuous_mem_bulk
    ((hW.continuous_fderiv (by simp)).clm_apply (continuous_const (y := axis i)))
  let g : D.Derivs (Point d) := WithLp.toLp 2 fun i => (hm i).toLp _
  have h : D.Represents (WithLp.toLp 2 (q.val.fst,g)) W :=
    ⟨hW,he,fun i => (hm i).coeFn_toLp⟩
  have hq : D.HasGrad q.val.fst q.val.snd := q.property
  have hg : q.val.snd = g := hq.unique h.hasGrad
  exact ⟨hW,he,by rw [hg]; exact h.2.2⟩

theorem bodyJet_rep (D : Domain d) (G : Background d) (t : ℝ) :
    D.Represents (bodyJet D G t).val (G.slice t) := by
  apply graph_rep (G.slice_smooth t)
  rw [bodyJet_fst]
  exact bodySlice_ae D G.smooth.continuous t

theorem divFree_smooth [NeZero d] (h : D.SmoothSolenoidal W)
    {u : D.Velocity} (hu : ⇑u =ᵐ[D.bulk] W) : D.DivFree u := by
  apply (Gauss.solenoidal_iff D u D.carrier).mpr
  intro φ hφ _ hs
  have he := h.transport hφ.contDiffOn
  have hz : (∫ x, φ x * ⟪D.normal x,W x⟫ ∂D.surface) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [D.ae_boundary] with x hx
    have ho : x ∉ D.carrier := by rw [← D.isOpen.interior_eq]; exact hx.2
    have hw : φ x = 0 := image_eq_zero_of_notMem_tsupport fun h => ho (hs h)
    simp [hw]
  rw [hz] at he
  have hi := (mul_eq_zero.mp he.symm).resolve_left (NNReal.coe_ne_zero.mpr
    (Area.surfaceScale_pos d).ne')
  refine Eq.trans (integral_congr_ae ?_) hi
  filter_upwards [hu] with x hx
  rw [hx,inner_gradient_left]

def totalJet (D : Domain d) (G : Background d) (w : ℝ → D.VGraph)
    (t : ℝ) : D.gradientGraph (Point d) := bodyJet D G t + D.toH1Graph (w t)

theorem totalJet_fst (D : Domain d) (G : Background d) (w : ℝ → D.VGraph) (t : ℝ) :
    (totalJet D G w t).val.fst = bodySlice D G.smooth.continuous t + D.VEmbed (w t) := by
  rw [← bodyJet_fst]
  rfl

theorem totalJet_continuous {w : ℝ → D.VGraph} (hw : ContinuousOn w (Icc a b))
    (G : Background d) : ContinuousOn (totalJet D G w) (Icc a b) :=
  (bodyJet_continuous D G).continuousOn.add (D.toH1Graph.continuous.comp_continuousOn hw)

theorem totalJet_divFree [NeZero d] (h : D.SmoothSolenoidal (G.slice t))
    (w : ℝ → D.VGraph) : D.DivFree (totalJet D G w t).val.fst := by
  rw [totalJet_fst]
  exact (D.solenoidal D.carrier).add_mem
    (divFree_smooth h (bodySlice_ae D G.smooth.continuous t))
    (D.divFree_of_mem_H (D.VEmbed_mem _).1)

end NavierStokes.Remainder
