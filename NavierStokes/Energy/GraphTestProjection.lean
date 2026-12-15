module

public import NavierStokes.Energy.TimeModulus

/-!
# Projecting graph tests onto physical Galerkin stages
-/

@[expose] public section

open Set Filter MeasureTheory
open scoped Topology RealInnerProductSpace ContDiff

noncomputable section

namespace NavierStokes.Domain

open Energy.Galerkin

variable {d : ℕ} (D : Domain d)

/-- The mass projection of a graph test, with values in the trial space. -/
def testProjection (n : ℕ) : D.VGraph →L[ℝ] D.trial n :=
  (D.trial n).orthogonalProjectionOnto.comp D.VEmbed

theorem testProjection_pair (n : ℕ) (z : D.VGraph) (y : D.trial n) :
    ⟪D.testProjection n z, y⟫ = ⟪D.VEmbed z, (y : D.Velocity)⟫ :=
  (D.trial n).inner_orthogonalProjectionOnto_eq_of_mem_right y (D.VEmbed z)

theorem testProjection_datum (n : ℕ) (z : D.VGraph) :
    D.testProjection n z = D.trialDatum n (D.VEmbed z) := by
  apply ext_inner_right ℝ
  intro y
  rw [D.testProjection_pair, ← D.trial_pair, D.trialLift_image]

/-- Lifted projections converge in the graph norm. -/
def graphProjection (n : ℕ) : D.VGraph →L[ℝ] D.VGraph :=
  (D.trialLift n).comp (D.testProjection n)

theorem graphProjection_eq (n : ℕ) (z : D.VGraph) :
    D.graphProjection n z = D.trialLift n (D.trialDatum n (D.VEmbed z)) := by
  rw [graphProjection, ContinuousLinearMap.comp_apply, D.testProjection_datum]

theorem graphProjection_le (n : ℕ) (z : D.VGraph) : ‖D.graphProjection n z‖ ≤ ‖z‖ := by
  rw [D.graphProjection_eq]
  exact D.spectral.norm n z

theorem graphProjection_tendsto (z : D.VGraph) :
    Tendsto (fun n => D.graphProjection n z) atTop (𝓝 z) := by
  simp only [D.graphProjection_eq]
  exact D.spectral.dense z

theorem graphProjection_pair (n : ℕ) (z : D.VGraph) (y : D.trial n) :
    ⟪D.graphProjection n z, D.trialLift n y⟫ = ⟪z, D.trialLift n y⟫ := by
  rw [D.graphProjection_eq]
  revert y
  unfold trialLift trialDatum trial
  rw [D.spectral_eq]
  intro y
  have he := projectV_orthogonal D.massInclusion_compact n z
    (lift_mem D.massInclusion_compact D.massInclusion_injective n y)
  rw [inner_sub_left, sub_eq_zero] at he
  change ⟪lift D.massInclusion_compact D.massInclusion_injective n
      (datum D.massInclusion_compact n (D.massInclusion z)), _⟫ = _
  exact (congrArg (fun p : D.VGraph =>
    ⟪p, lift D.massInclusion_compact D.massInclusion_injective n y⟫)
    (lift_datum D.massInclusion_compact D.massInclusion_injective n z)).trans he.symm

theorem graphProjection_viscosity (n : ℕ) (z : D.VGraph) (y : D.trial n) :
    ⟪(D.graphProjection n z).val.snd, (D.trialLift n y).val.snd⟫ =
      ⟪z.val.snd, (D.trialLift n y).val.snd⟫ := by
  have hm : ⟪D.VEmbed (D.graphProjection n z), D.VEmbed (D.trialLift n y)⟫ =
      ⟪D.VEmbed z, D.VEmbed (D.trialLift n y)⟫ := by
    conv_rhs => rw [D.trial_pair]
    rw [D.graphProjection_eq, D.trialLift_image, D.trialLift_image]
    rfl
  have he := (D.VGraph_inner (D.graphProjection n z) (D.trialLift n y)).symm.trans
    ((D.graphProjection_pair n z y).trans (D.VGraph_inner z (D.trialLift n y)))
  exact add_left_cancel (he.trans (congrArg (fun s => s +
    ⟪z.val.snd, (D.trialLift n y).val.snd⟫) hm.symm))

theorem testProjection_deriv {φ : ℝ → D.VGraph} (hφ : ContDiff ℝ ∞ φ) (n : ℕ) (t : ℝ) :
    HasDerivAt (fun r => D.testProjection n (φ r)) (D.testProjection n (deriv φ t)) t :=
  (D.testProjection n).hasFDerivAt.comp_hasDerivAt t
    (hφ.differentiable (by simp) t).hasDerivAt

end NavierStokes.Domain
