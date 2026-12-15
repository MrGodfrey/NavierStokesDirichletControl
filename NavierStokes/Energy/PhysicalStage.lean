module

public import NavierStokes.Energy.GalerkinFrame
public import NavierStokes.Spaces.Rellich
public import NavierStokes.Spaces.Poincare
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Physical Galerkin truncation on the solenoidal zero-trace graph

The ambient Hilbert space is all bulk velocities. The spectral projections
converge in mass norm on the closure of the physical test space. The jet norm
includes the mass term, which must be subtracted for the Dirichlet form.
-/

@[expose] public section

open Set Filter Topology Metric
open scoped RealInnerProductSpace

noncomputable section

namespace NavierStokes.Domain

open Energy.Galerkin

variable {d : ℕ} (D : Domain d)

theorem VGraph_inner (u v : D.VGraph) :
    ⟪u, v⟫ = ⟪D.VEmbed u, D.VEmbed v⟫ + ⟪u.val.snd, v.val.snd⟫ := rfl

theorem VGraph_norm_sq (u : D.VGraph) :
    ‖u‖ ^ 2 = ‖D.VEmbed u‖ ^ 2 + ‖u.val.snd‖ ^ 2 := by
  simp only [← real_inner_self_eq_norm_sq, D.VGraph_inner]

/-- The graph Poincaré constant for squared norms. -/
def graphFactor : ℝ := 1 + diam D.carrier ^ 2

theorem graphFactor_pos : 0 < D.graphFactor := by
  unfold graphFactor
  positivity

theorem VGraph_coercive [NeZero d] (u : D.VGraph) :
    ‖u‖ ^ 2 ≤ D.graphFactor * ‖u.val.snd‖ ^ 2 := by
  have hp : ‖D.VEmbed u‖ ≤ diam D.carrier * ‖u.val.snd‖ :=
    D.poincare_closure (z := u.val) u.property.1.2
  rw [D.VGraph_norm_sq, graphFactor]
  nlinarith only [pow_le_pow_left₀ (norm_nonneg _) hp 2]

/-- Inverse Riesz isometry for the graph inner product. -/
def VRiesz : D.VDual →L[ℝ] D.VGraph :=
  (InnerProductSpace.toDual ℝ D.VGraph).symm.toContinuousLinearEquiv.toContinuousLinearMap

theorem VRiesz_norm (f : D.VDual) : ‖D.VRiesz f‖ = ‖f‖ :=
  (InnerProductSpace.toDual ℝ D.VGraph).symm.norm_map f

theorem VRiesz_test (f : D.VDual) (u : D.VGraph) : ⟪u, D.VRiesz f⟫ = f u := by
  rw [real_inner_comm, ← InnerProductSpace.toDual_apply_apply]
  exact congrArg (fun g : D.VDual => g u) ((InnerProductSpace.toDual ℝ D.VGraph).apply_symm_apply f)

theorem VRiesz_load (v : D.Velocity) : D.VRiesz (D.load v) = D.VAdjoint v :=
  (InnerProductSpace.toDual ℝ D.VGraph).symm_apply_apply _

/-- Use the scalar actions induced by the inner products at the abstract
operator interface, including for the nested Sobolev subtypes. -/
abbrev HilbertMap (V H : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] := V →L[ℝ] H

def massInclusion : HilbertMap D.VGraph D.Velocity := D.VEmbed

theorem massInclusion_compact : IsCompactOperator D.massInclusion := D.VEmbed_isCompactOperator

theorem massInclusion_injective : Function.Injective D.massInclusion := D.VEmbed_injective

theorem has_spectral :
    ∃ r : Frame (V := D.VGraph) (H := D.Velocity) D.VEmbed,
      r = makeFrame (i := D.massInclusion) D.massInclusion_compact D.massInclusion_injective :=
  ⟨_, rfl⟩

/-- Separate the concrete spectral construction from reduction of the
nested space projections in later type checking. -/
def spectral : Frame (V := D.VGraph) (H := D.Velocity) D.VEmbed :=
  D.has_spectral.choose

theorem spectral_eq : D.spectral =
    makeFrame (i := D.massInclusion) D.massInclusion_compact D.massInclusion_injective :=
  D.has_spectral.choose_spec

abbrev trial (n : ℕ) := D.spectral.space n
abbrev trialLift (n : ℕ) := D.spectral.J n
abbrev trialDatum (n : ℕ) := D.spectral.data n

instance trial_finite (n : ℕ) : FiniteDimensional ℝ (D.trial n) := D.spectral.finite n

theorem trialLift_image (n : ℕ) (y : D.trial n) : D.VEmbed (D.trialLift n y) = y :=
  D.spectral.image n y

theorem trial_mem_V (n : ℕ) (y : D.trial n) : (y : D.Velocity) ∈ D.V :=
  D.trialLift_image n y ▸ D.VEmbed_mem (D.trialLift n y)

theorem trial_hasGrad (n : ℕ) (y : D.trial n) :
    D.HasGrad (y : D.Velocity) (D.trialLift n y).val.snd := by
  have h := D.VEmbed_hasGrad (D.trialLift n y)
  rwa [D.trialLift_image] at h

theorem trialDatum_tendsto {y : D.Velocity} (hy : y ∈ closure D.V) :
    Tendsto (fun n => (D.trialDatum n y : D.Velocity)) atTop (𝓝 y) := by
  rw [← D.range_VEmbed] at hy
  exact D.spectral.approx y hy

end NavierStokes.Domain
