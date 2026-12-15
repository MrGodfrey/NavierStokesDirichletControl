module

public import NavierStokes.Pressure.Linear
import Mathlib.Tactic.Linarith

/-!
# A continuous local spatial divergence inverse on test functions

The output may be taken in any ambient open spacetime set containing
the tripled cylinder. The fixed density is independent of time and has
unit spatial integral. No spatial moment assumption is needed unless the
correction term is to disappear.
-/

@[expose] public section

namespace NavierStokes.Pressure

noncomputable section

open Set MeasureTheory Metric TopologicalSpace
open scoped Distributions

variable {d : ℕ} {I : Opens ℝ} {c : Point d} {r : ℝ}
  {U : Opens (SpaceTime d)}

def testSupport (f : 𝓓(U, ℝ)) : Compacts (SpaceTime d) :=
  ⟨tsupport f, f.hasCompactSupport⟩

def onSupport (f : 𝓓(U, ℝ)) : 𝓓_{testSupport f}(SpaceTime d, ℝ) :=
  .of_support_subset f.contDiff subset_closure

def solveIntoCLM (hr : 0 < r) (hU : cylinder I c (3*r) ≤ U) (ρ : 𝓓(openBall c r, ℝ))
    (i : Fin d) : 𝓓(cylinder I c r, ℝ) →L[ℝ] 𝓓(U, ℝ) :=
  TestFunction.limitCLM ℝ
    (fun f => TestFunction.ofSupportedIn
      ((enclosing_subset hr (K := testSupport f) f.tsupport_subset).trans hU)
      (solveCompact hr ρ i f.tsupport_subset (onSupport f)))
    (fun _ hK => TestFunction.ofSupportedInCLM ℝ ((enclosing_subset hr hK).trans hU)
      ∘L solveCompact hr ρ i hK)
    (fun _ _ _ => TestFunction.ext fun _ => rfl)

theorem solveIntoCLM_apply (hr : 0 < r) (hU : cylinder I c (3*r) ≤ U)
    (ρ : 𝓓(openBall c r, ℝ)) (i : Fin d) (f : 𝓓(cylinder I c r, ℝ)) :
    ⇑(solveIntoCLM hr hU ρ i f) = solve c r ρ f i := rfl

def solveCLM (I : Opens ℝ) (hr : 0 < r) (ρ : 𝓓(openBall c r, ℝ)) (i : Fin d) :
    𝓓(cylinder I c r, ℝ) →L[ℝ] 𝓓(cylinder I c (3*r), ℝ) :=
  solveIntoCLM hr le_rfl ρ i

def dx (i : Fin d) : 𝓓(U, ℝ) →L[ℝ] 𝓓(U, ℝ) :=
  TestFunction.lineDerivCLM ℝ ((0 : ℝ),axis i)

theorem dx_apply (i : Fin d) (f : 𝓓(U, ℝ)) (z : SpaceTime d) :
    dx i f z = fderiv ℝ f z (0,axis i) := by
  rw [dx, TestFunction.lineDerivCLM_apply_of_le le_top]
  exact (f.contDiff.differentiable (by simp) z).lineDeriv_eq_fderiv

theorem solveIntoCLM_div (hr : 0 < r) (hU : cylinder I c (3*r) ≤ U)
    (ρ : 𝓓(openBall c r, ℝ)) (unit : (∫ y, ρ y) = 1)
    (f : 𝓓(cylinder I c r, ℝ)) (z : SpaceTime d) :
    (∑ i, dx i (solveIntoCLM hr hU ρ i f) z) = f z - ρ z.2 * sliceMass f z.1 := by
  simp only [dx_apply, solveIntoCLM_apply]
  exact solve_div c r ρ.contDiff f.contDiff (density_off ρ)
    (fun _ hy _ => f.zero_on_compl fun h => hy (ball_subset_closedBall h.2)) unit z

theorem solveCLM_div (hr : 0 < r) (ρ : 𝓓(openBall c r, ℝ)) (unit : (∫ y, ρ y) = 1)
    (f : 𝓓(cylinder I c r, ℝ)) (z : SpaceTime d) :
    (∑ i, dx i (solveCLM I hr ρ i f) z) = f z - ρ z.2 * sliceMass f z.1 :=
  solveIntoCLM_div hr le_rfl ρ unit f z

theorem small_subset (hr : 0 < r) (hU : cylinder I c (3*r) ≤ U) : cylinder I c r ≤ U :=
  fun _ hz => hU ⟨hz.1, ball_subset_ball (by linarith : r ≤ 3*r) hz.2⟩

theorem solveIntoCLM_zero_mass (hr : 0 < r) (hU : cylinder I c (3*r) ≤ U)
    (ρ : 𝓓(openBall c r, ℝ)) (unit : (∫ y, ρ y) = 1)
    (f : 𝓓(cylinder I c r, ℝ)) (hm : ∀ t, sliceMass f t = 0) :
    (∑ i, dx i (solveIntoCLM hr hU ρ i f)) = (TestFunction.monoCLM ℝ f : 𝓓(U, ℝ)) := by
  apply TestFunction.ext
  intro z
  rw [TestFunction.monoCLM_apply, ite_eq_left ⟨le_rfl, small_subset hr hU⟩]
  have h := solveIntoCLM_div hr hU ρ unit f z
  rw [hm, mul_zero, sub_zero] at h
  simpa using h

end
end NavierStokes.Pressure
