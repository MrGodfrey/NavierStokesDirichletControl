module

public import NavierStokes.Energy.MixedGraph
public import NavierStokes.Spaces.GeneralRellich
public import NavierStokes.Energy.GalerkinFrame

/-!
# Spectral approximation with free normal trace on the patch

The mass embedding takes values in all velocities. Convergence of the
initial truncations uses only membership in the L² closure of VNormal.
-/

@[expose] public section

open Set Filter Topology
open scoped RealInnerProductSpace

noncomputable section

namespace NavierStokes.Domain

open Energy.Galerkin

variable {d : ℕ} (D : Domain d) (Γ : Set (Point d))

abbrev MixedMap (V H : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] := V →L[ℝ] H

def mixedInclusion : MixedMap (D.NormalGraph Γ) D.Velocity := D.normalEmbed Γ

theorem mixedInclusion_compact : IsCompactOperator (D.mixedInclusion Γ) :=
  D.normalEmbed_isCompactOperator Γ

theorem mixedInclusion_injective : Function.Injective (D.mixedInclusion Γ) :=
  D.normalEmbed_injective Γ

variable [NeZero d]

theorem has_mixedSpectral :
    ∃ r : Frame (V := D.NormalGraph Γ) (H := D.Velocity) (D.normalEmbed Γ),
      r = @makeFrame (D.NormalGraph Γ) D.Velocity _ (D.normalGraphInnerProduct Γ) _ _ _ _
        (D.mixedInclusion Γ)
        (D.mixedInclusion_compact Γ)
        (D.mixedInclusion_injective Γ) := ⟨_, rfl⟩

def mixedSpectral : Frame (V := D.NormalGraph Γ) (H := D.Velocity) (D.normalEmbed Γ) :=
  (D.has_mixedSpectral Γ).choose

theorem mixedSpectral_eq : D.mixedSpectral Γ =
    @makeFrame (D.NormalGraph Γ) D.Velocity _ (D.normalGraphInnerProduct Γ) _ _ _ _
        (D.mixedInclusion Γ)
        (D.mixedInclusion_compact Γ)
      (D.mixedInclusion_injective Γ) := (D.has_mixedSpectral Γ).choose_spec

abbrev mixedTrial (n : ℕ) := (D.mixedSpectral Γ).space n
abbrev mixedLift (n : ℕ) := (D.mixedSpectral Γ).J n
abbrev mixedDatum (n : ℕ) := (D.mixedSpectral Γ).data n

instance mixedTrial_finite (n : ℕ) : FiniteDimensional ℝ (D.mixedTrial Γ n) :=
  (D.mixedSpectral Γ).finite n

theorem mixedLift_image (n : ℕ) (x : D.mixedTrial Γ n) :
    D.normalEmbed Γ (D.mixedLift Γ n x) = x :=
  (D.mixedSpectral Γ).image n x

theorem mixedDatum_tendsto {y : D.Velocity} (hy : y ∈ closure (D.VNormal Γ)) :
    Tendsto (fun n => (D.mixedDatum Γ n y : D.Velocity)) atTop (𝓝 y) := by
  rw [← D.range_normalEmbed Γ] at hy
  exact (D.mixedSpectral Γ).approx y hy

end NavierStokes.Domain
