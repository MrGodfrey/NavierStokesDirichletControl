module

public import NavierStokes.Pressure.Projection

/-!
# Moving a slice integral between two densities on a ball

The input can be an arbitrary compactly supported test whose times lie
in I. The output is a vector of tests in the tripled ball or any larger
open set U, with the prescribed difference as its spatial divergence.
-/

@[expose] public section

namespace NavierStokes.Pressure

noncomputable section

open Set MeasureTheory TopologicalSpace
open scoped Distributions

variable {d : ℕ} {I : Opens ℝ} {c : Point d} {r : ℝ}
  {U V : Opens (SpaceTime d)}

def transferCLM (hr : 0 < r) (hV : ∀ z ∈ V, z.1 ∈ I) (hU : cylinder I c (3*r) ≤ U)
    (ρ σ : 𝓓(openBall c r, ℝ)) (i : Fin d) : 𝓓(V, ℝ) →L[ℝ] 𝓓(U, ℝ) :=
  solveIntoCLM hr hU σ i ∘L projectCLM hV ρ

theorem transferCLM_div (hr : 0 < r) (hV : ∀ z ∈ V, z.1 ∈ I)
    (hU : cylinder I c (3*r) ≤ U)
    (ρ σ : 𝓓(openBall c r, ℝ)) (hρ : (∫ y, ρ y) = 1) (hσ : (∫ y, σ y) = 1)
    (f : 𝓓(V, ℝ)) (z : SpaceTime d) :
    (∑ i, dx i (transferCLM hr hV hU ρ σ i f) z) =
      (ρ z.2 - σ z.2) * sliceMass f z.1 := by
  have h := solveIntoCLM_div hr hU σ hσ (projectCLM hV ρ f) z
  have hm : sliceMass (projectCLM hV ρ f) z.1 = sliceMass f z.1 :=
    sliceMass_project (ρ := ⇑ρ) hρ f z.1
  rw [hm, projectCLM_apply, ← sub_mul] at h
  exact h

variable {K : Compacts (SpaceTime d)}

def solveOnCompact (hr : 0 < r) (hU : cylinder I c (3*r) ≤ U)
    (hK : (K : Set (SpaceTime d)) ⊆ cylinder I c r) (ρ : 𝓓(openBall c r, ℝ)) (i : Fin d) :
    𝓓_{K}(SpaceTime d, ℝ) →L[ℝ] 𝓓(U, ℝ) :=
  solveIntoCLM hr hU ρ i ∘L TestFunction.ofSupportedInCLM ℝ hK

theorem solveOnCompact_div (hr : 0 < r) (hU : cylinder I c (3*r) ≤ U)
    (hK : (K : Set (SpaceTime d)) ⊆ cylinder I c r)
    (ρ : 𝓓(openBall c r, ℝ)) (hρ : (∫ y, ρ y) = 1)
    (f : 𝓓_{K}(SpaceTime d, ℝ)) (z : SpaceTime d) :
    (∑ i, dx i (solveOnCompact hr hU hK ρ i f) z) = f z - ρ z.2 * sliceMass f z.1 :=
  solveIntoCLM_div hr hU ρ hρ (TestFunction.ofSupportedIn hK f) z

end
end NavierStokes.Pressure
