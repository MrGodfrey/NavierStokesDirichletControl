module

public import NavierStokes.Stokes.Primitive
import Mathlib.Tactic.Linarith

/-!
# Maximal regularity existence for a compactly embedded Hilbert form

The single subsequence below is only needed to read the equation at
almost every time. Both paths and derivatives converge strongly along
the entire approximation sequence.
-/

@[expose] public section

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology

noncomputable section

namespace NavierStokes.Stokes

open Energy Energy.Galerkin

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace V] [CompleteSpace H]
    {i : V →L[ℝ] H} {a b : ℝ} {x : V} {f : ℝ → H} {w : ℝ → V} {d : ℝ → H}
    (hc : IsCompactOperator i) (hi : Function.Injective i)

include hc hi in
theorem solve (hab : a ≤ b) (x : V) (hf : MemLp f 2 (timeMeasure a b)) :
    ∃ w d, StrongSolution i a b x f w d := by
  let F := fun t => solenoidal i (f t)
  have hF : MemLp F 2 (timeMeasure a b) := hf.continuousLinearMap_comp (solenoidal i)
  have hx := projectV_tendsto hc hi x
  have hG := project_L2 hc hi hF (ae_of_all _ fun t => solenoidal_mem i (f t))
  choose W D hs using fun n => approximate hc hi n hab x hF
  obtain ⟨hW,hD⟩ := Approximation.cauchy hab hs
    (fun n => hF.continuousLinearMap_comp (projectH hc n)) hx.cauchySeq hG.cauchySeq
  obtain ⟨u,hu⟩ := uniform_limit hW
  obtain ⟨g,hg⟩ := cauchySeq_tendsto_of_complete hD
  have hm := fun n => (hs n).rate
  refine ⟨u,g,?_,?_,Lp.memLp g,fun t ht =>
    primitive_limit hs hx hu (weak_rate hm hg) ht,?_⟩
  · exact tendsto_nhds_unique (hu.tendsto_at (left_mem_Icc.mpr hab))
      (hx.congr fun n => (hs n).initial.symm)
  · exact hu.continuousOn (Eventually.frequently (Eventually.of_forall
      fun n => (hs n).ac.continuousOn.mono Icc_subset_uIcc))
  · obtain ⟨φ,hφ,hlim⟩ := ae_rate hm hg
    filter_upwards [hlim,ae_all_iff.mpr (fun n => (hs (φ n)).equation),
      ae_restrict_mem measurableSet_Ioo] with t ht he ht' z
    have hw := (hu.tendsto_at (Ioo_subset_Icc_self ht')).comp hφ.tendsto_atTop
    have hz := (tendsto_const_nhds (x := z)).inner (𝕜 := ℝ) hw
    have hd := (tendsto_const_nhds (x := i z)).inner (𝕜 := ℝ) ht
    have hf' := (project_tendsto hc hi (solenoidal_mem i (f t))).comp hφ.tendsto_atTop
    rw [← solenoidal_test i z (f t)]
    exact tendsto_nhds_unique ((hz.add hd).congr (fun n => he n z))
      (tendsto_const_nhds.inner hf')

namespace StrongSolution

omit [CompleteSpace V] [CompleteSpace H] in
theorem sub {y : V} {g e : ℝ → H} {u : ℝ → V}
    (h : StrongSolution i a b x f w d) (k : StrongSolution i a b y g u e) :
    StrongSolution i a b (x-y) (f-g) (w-u) (d-e) where
  initial := by rw [Pi.sub_apply,h.initial,k.initial]
  continuous := h.continuous.sub k.continuous
  rate := h.rate.sub k.rate
  primitive := by
    intro t ht
    have hm := timeMeasure_Ioc_le (show a ≤ a from le_rfl) ht.2
    rw [Pi.sub_apply,map_sub,h.primitive t ht,k.primitive t ht,map_sub,
      integral_sub' ((h.rate.mono_measure hm).integrable (by norm_num))
        ((k.rate.mono_measure hm).integrable (by norm_num))]
    abel
  equation := by
    filter_upwards [h.equation,k.equation] with t ht kt z
    simp only [Pi.sub_apply,inner_sub_right]
    linarith only [ht z,kt z]

theorem adjoint (h : StrongSolution i a b x f w d) :
    ∀ᵐ t ∂timeMeasure a b, ContinuousLinearMap.adjoint i ((f-d) t) = w t := by
  filter_upwards [h.equation] with t ht
  refine ext_inner_left ℝ fun z => ?_
  rw [ContinuousLinearMap.adjoint_inner_right,Pi.sub_apply,inner_sub_right]
  exact (eq_sub_of_add_eq (ht z)).symm

end StrongSolution
end NavierStokes.Stokes
