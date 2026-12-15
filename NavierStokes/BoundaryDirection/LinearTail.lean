module

public import NavierStokes.BoundaryDirection.LinearRemainder
import Mathlib.Tactic.Linarith

/-!
# Homogeneous tail and endpoint of a lifted linear solution

Right continuity yields vanishing at the cutoff point, whereas the equation uses only times strictly after it.
-/

@[expose] public section

open Set Filter MeasureTheory
open scoped ContDiff RealInnerProductSpace Topology

noncomputable section

namespace NavierStokes.BoundaryDirection

variable {d : ℕ}

open Domain Linear Linear.Boundary NormalWave Pressure Strong
open Remainder (bodyJet bodyJet_rep bodyJet_fst totalJet totalJet_fst)

variable {D : Domain d} {a b t R : ℝ}

variable {B A : Background d} {x : D.VGraph} {v : ℝ → D.VGraph} {e : D.Path} {s : ℝ}

theorem closed_off (h : ∀ t > s, ∀ x, A.field (t,x) = 0) (ht : s ≤ t) (y : Point d) :
    A.field (t,y) = 0 := by
  have hc : Continuous (fun r => A.field (r,y)) :=
    A.smooth.continuous.comp (continuous_id.prodMk continuous_const)
  exact tendsto_nhds_unique ((hc.tendsto t).mono_left nhdsWithin_le_nhds)
    (tendsto_const_nhds.congr' ((eventually_mem_nhdsWithin (s:=Ioi t)).mono
      fun r hr => (h r (lt_of_le_of_lt ht hr) y).symm))

theorem counterLoad_off (D : Domain d) (B : Background d)
    (h : ∀ t > s, ∀ x, A.field (t,x) = 0) (ht : s < t) :
    counterLoad D B A t = 0 := by
  obtain ⟨C,_,hc⟩ := counter_bound D B s t 0
  apply Lp.ext
  filter_upwards [bodySlice_ae D (counter_smooth B A).continuous t,
    Lp.coeFn_zero (Point d) 2 D.bulk,ae_restrict_mem D.isOpen.measurableSet] with x hx hz hy
  refine hx.trans (Eq.trans ?_ hz.symm)
  have hA : JetBound 2 A.field (t,x) 0 := by
    apply (jet_zero (F := Point d) 2 (t,x)).congr
    filter_upwards [continuousAt_fst.preimage_mem_nhds (lt_mem_nhds ht)] with z hz
    exact (h z.1 hz z.2).symm
  have he := (hc (right_mem_Icc.mpr ht.le) hy hA).base
  rw [mul_zero] at he
  exact norm_le_zero_iff.mp he

theorem WallEvolution.tail [NeZero d] (H : WallEvolution D B A a b x v e R)
    (ha : a ≤ s) (hb : s ≤ b) (h : ∀ t > s, ∀ x, A.field (t,x) = 0) :
    ∃ w : ℝ → D.VGraph, ∃ r : D.Path, Solution D.massInclusion (B.forward D)
      s b (w s) 0 w r ∧ ∀ t ∈ Icc s b, totalJet D A v t = D.toH1Graph (w t) := by
  have hw := (H.solve.restrict ha hb le_rfl).strong
  refine ⟨v,_,⟨hw.initial,hw.continuous,hw.rate,hw.primitive,?_⟩,
    fun _ ht => total_off D v (closed_off h ht.1)⟩
  filter_upwards [hw.equation,ae_restrict_mem measurableSet_Ioo] with t ht hs
  simpa only [rhs,counterLoad_off D B h hs.1,Pi.zero_apply] using ht

end NavierStokes.BoundaryDirection
