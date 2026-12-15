module

public import NavierStokes.Spaces.HighTest
public import NavierStokes.Spaces.HighDistribution
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

/-!
# Automatic continuity for L²-valued test functionals

The L² norm is lower semicontinuous if all scalar pairings with tests
are continuous. On a barrelled domain this yields norm continuity.
-/

@[expose] public section

open Set Filter MeasureTheory
open scoped RealInnerProductSpace Distributions Topology

noncomputable section

namespace NavierStokes.Domain.High

variable {d : ℕ} {D : Domain d}

def testToL2 (D : Domain d) : 𝓓(D.region, ℝ) →ₗ[ℝ] D.Bulk ℝ where
  toFun := D.testScalar
  map_add' φ ψ := by
    apply Lp.ext
    refine (D.testScalar_ae _).trans ?_
    exact ((Lp.coeFn_add _ _).trans ((D.testScalar_ae φ).add (D.testScalar_ae ψ))).symm
  map_smul' c φ := by
    apply Lp.ext
    refine (D.testScalar_ae _).trans ?_
    filter_upwards [Lp.coeFn_smul c (D.testScalar φ),D.testScalar_ae φ] with x hx he
    simp [hx,he]

theorem testScalar_dense (D : Domain d) : DenseRange D.testScalar := by
  have h : (LinearMap.range (testToL2 D)).topologicalClosure = ⊤ := by
    rw [Submodule.topologicalClosure_eq_top_iff,Submodule.eq_bot_iff]
    intro u hu
    apply D.toDistribution_injective
    rw [map_zero]
    ext φ
    rw [← D.testScalar_inner,real_inner_comm]
    exact (Submodule.mem_orthogonal _ _).mp hu (testToL2 D φ) ⟨φ,rfl⟩
  intro u
  change u ∈ (LinearMap.range (testToL2 D)).topologicalClosure
  rw [h]
  exact Submodule.mem_top

theorem norm_le_test {u : D.Bulk ℝ} {r : ℝ} (hr : 0 ≤ r) :
    ‖u‖ ≤ r ↔ ∀ φ, ‖ofL2 D u φ‖ ≤ r * ‖D.testScalar φ‖ := by
  simp only [ofL2_apply,← D.testScalar_inner]
  refine ⟨fun h φ => (norm_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right h (norm_nonneg _)),?_⟩
  intro h
  by_cases hu : u = 0
  · simpa [hu]
  have h' : ‖⟪u,u⟫‖ ≤ r * ‖u‖ :=
    (testScalar_dense D).induction_on (p := fun v => ‖⟪u,v⟫‖ ≤ r * ‖v‖) u
      (isClosed_le (continuous_const.inner continuous_id).norm
        (continuous_const.mul continuous_norm)) h
  rw [real_inner_self_eq_norm_sq,Real.norm_of_nonneg (sq_nonneg _),sq] at h'
  exact le_of_mul_le_mul_right h' (norm_pos_iff.mpr hu)

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [BarrelledSpace ℝ E]

theorem continuous_of_tests (L : E →ₗ[ℝ] D.Bulk ℝ)
    (h : ∀ φ, Continuous fun x => ofL2 D (L x) φ) : Continuous L := by
  let p := (normSeminorm ℝ (D.Bulk ℝ)).comp L
  have hl : LowerSemicontinuous p := by
    rw [lowerSemicontinuous_iff_isClosed_preimage]
    intro r
    change IsClosed {x | ‖L x‖ ≤ r}
    by_cases hr : 0 ≤ r
    · simp only [norm_le_test hr,ofPred_forall]
      exact isClosed_iInter fun φ => isClosed_le (h φ).norm continuous_const
    · have hn : ∀ x, ¬ ‖L x‖ ≤ r := fun x hx => hr ((norm_nonneg _).trans hx)
      simp [hn]
  have hc : Continuous (fun x => ‖L x‖) := p.continuous_of_lowerSemicontinuous hl
  apply continuous_of_continuousAt_zero L
  rw [ContinuousAt,map_zero,tendsto_zero_iff_norm_tendsto_zero]
  simpa using hc.tendsto 0

end NavierStokes.Domain.High
