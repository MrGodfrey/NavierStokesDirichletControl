module

public import NavierStokes.Spaces.HighOperators
public import NavierStokes.Potential.Regularity
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions

/-!
# Neumann point evaluations on fixed-support smooth tests

The restriction to the domain makes sense for every compact support,
including supports meeting the wall. For interior supports this agrees
with the scalar test embedding used in the distributional formulation.
-/

@[expose] public section

open Set Filter MeasureTheory TopologicalSpace
open scoped Distributions Topology ContDiff

noncomputable section

namespace NavierStokes.Domain

variable {d : ℕ} (D : Domain d)

namespace High

local instance volume_finite : IsFiniteMeasure D.bulk := by
  constructor
  rw [bulk,Measure.restrict_apply_univ]
  exact (measure_mono subset_closure).trans_lt D.compact_closure.measure_lt_top

def input (K : Compacts (Point d)) : 𝓓_{K}(Point d, ℝ) →L[ℝ] D.Bulk ℝ :=
  BoundedContinuousFunction.toLp 2 D.bulk ℝ ∘L
    ContDiffMapSupportedIn.toBoundedContinuousFunctionCLM ℝ

theorem input_ae {K : Compacts (Point d)} (φ : 𝓓_{K}(Point d, ℝ)) :
    ⇑(input D K φ) =ᵐ[D.bulk] φ :=
  BoundedContinuousFunction.coeFn_toLp 2 D.bulk ℝ
    (ContDiffMapSupportedIn.toBoundedContinuousFunctionCLM ℝ φ)

theorem input_eq_testScalar {K : Compacts (Point d)} (hK : (K : Set (Point d)) ⊆ D.region)
    (φ : 𝓓_{K}(Point d, ℝ)) :
    input D K φ = D.testScalar (TestFunction.ofSupportedInCLM ℝ hK φ) :=
  Lp.ext ((input_ae D φ).trans (D.testScalar_ae (TestFunction.ofSupportedInCLM ℝ hK φ)).symm)

variable [NeZero d]

def solution (K : Compacts (Point d)) : 𝓓_{K}(Point d, ℝ) →L[ℝ] D.Bulk ℝ :=
  D.scalarEmbed ∘L D.neumann ∘L input D K

theorem solution_all {K : Compacts (Point d)} (φ : 𝓓_{K}(Point d, ℝ)) :
    D.HasAllGrad (solution D K φ) := D.neumann_all φ.contDiff (input_ae D φ)

end High

variable [NeZero d]

theorem neumann_point_continuous (x : Point d) (hx : x ∈ D.carrier)
    {K : Compacts (Point d)} (hK : (K : Set (Point d)) ⊆ D.region) :
    Continuous (fun φ : 𝓓_{K}(Point d, ℝ) =>
      fderiv ℝ (D.highRep (D.neumann
        (D.testScalar (TestFunction.ofSupportedInCLM ℝ hK φ))).val.fst) x) := by
  have := High.test_baire K
  have he := continuous_highRep_fderivWithin (High.solution D K)
    (High.solution_all D) x (subset_closure hx)
  simp only [fderivWithin_of_mem_nhds (mem_of_superset (D.isOpen.mem_nhds hx) subset_closure),
    High.solution,ContinuousLinearMap.comp_apply,
    High.input_eq_testScalar D hK] at he
  exact he

end NavierStokes.Domain
