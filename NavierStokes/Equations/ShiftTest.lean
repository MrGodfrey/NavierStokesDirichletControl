module

public import NavierStokes.Equations.ShiftMeasure

/-!
# Time translation on test functions and distributions

A test on the shifted cylinder is evaluated at the translated point.
The transpose translates any distributional pressure. On fixed compact
supports, translation preserves every sup seminorm of the derivatives.
-/

@[expose] public section

namespace NavierStokes

noncomputable section

open MeasureTheory TopologicalSpace Set
open scoped Distributions ContDiff

variable {d : ℕ}

namespace TimeShift

variable (h : ℝ) (K : Compacts (SpaceTime d))

def precompact : Compacts (SpaceTime d) :=
  ⟨(Homeomorph.addRight ((h,0) : SpaceTime d)) ⁻¹' (K : Set (SpaceTime d)),
    (Homeomorph.addRight ((h,0) : SpaceTime d)).isCompact_preimage.mpr K.isCompact⟩

def pullCompact : 𝓓_{K}(SpaceTime d, ℝ) →L[ℝ] 𝓓_{precompact h K}(SpaceTime d, ℝ) :=
  ContDiffMapSupportedIn.mkCLM ℝ (fun φ z => φ (z + (h,0)))
    (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    (fun φ => φ.contDiff.comp (contDiff_id.add contDiff_const))
    (fun φ _ hz => φ.zero_on_compl hz)
    (by
      intro i _
      refine ⟨{i},1,zero_le_one,?_⟩
      intro φ z _
      rw [iteratedFDeriv_comp_add_right, one_mul]
      exact (ContDiffMapSupportedIn.norm_iteratedFDeriv_apply_le_seminorm_top ℝ).trans
        (Seminorm.le_finset_sup_apply (Finset.mem_singleton_self i)))

end TimeShift

namespace Domain

variable (D : Domain d) {a b : ℝ} (h : ℝ)

theorem pull_mem {z : SpaceTime d} (hz : z + (h,0) ∈ D.cylinder (a+h) (b+h)) :
    z ∈ D.cylinder a b := by
  change z.1 + h ∈ Ioo (a+h) (b+h) ∧ z.2 + 0 ∈ D.carrier at hz
  change z.1 ∈ Ioo a b ∧ z.2 ∈ D.carrier
  simpa only [mem_Ioo, add_lt_add_iff_right, add_zero] using hz

def pullTest : D.Test (a+h) (b+h) →L[ℝ] D.Test a b :=
  TestFunction.limitCLM ℝ
    (fun φ => ⟨fun z => φ (z + (h,0)),
      φ.contDiff.comp (contDiff_id.add contDiff_const),
      φ.hasCompactSupport.comp_homeomorph (Homeomorph.addRight (h,0)), by
        change tsupport (φ ∘ Homeomorph.addRight ((h,0) : SpaceTime d)) ⊆ _
        rw [tsupport_comp_eq_preimage]
        exact fun _ hz => D.pull_mem h (φ.tsupport_subset hz)⟩)
    (fun K hK => TestFunction.ofSupportedInCLM ℝ
      (K := TimeShift.precompact h K) (fun _ hz => D.pull_mem h (hK hz))
        ∘L TimeShift.pullCompact h K)
    (fun _ _ _ => TestFunction.ext fun _ => rfl)

theorem pullTest_apply (φ : D.Test (a+h) (b+h)) (z : SpaceTime d) :
    D.pullTest h φ z = φ (z + (h,0)) := rfl

theorem pullTest_time (φ : D.Test (a+h) (b+h)) (t : ℝ) (x : Point d) :
    D.pullTest h φ (t-h,x) = φ (t,x) := by
  rw [pullTest_apply]
  change φ (t-h+h,x+0) = φ (t,x)
  rw [sub_add_cancel, add_zero]

theorem pullTest_line (φ : D.Test (a+h) (b+h)) (v : SpaceTime d) :
    D.pullTest h (TestFunction.lineDerivCLM ℝ v φ) =
      TestFunction.lineDerivCLM ℝ v (D.pullTest h φ) := by
  apply TestFunction.ext
  intro z
  rw [pullTest_apply, TestFunction.lineDerivCLM_apply_of_le le_top,
    TestFunction.lineDerivCLM_apply_of_le le_top,
    (φ.contDiff.differentiable (by simp) _).lineDeriv_eq_fderiv,
    ((D.pullTest h φ).contDiff.differentiable (by simp) _).lineDeriv_eq_fderiv]
  change _ = fderiv ℝ (fun y => φ (y + (h,0))) z v
  rw [fderiv_comp_add_right]

theorem pullTest_dx (φ : D.Test (a+h) (b+h)) (i : Fin d) :
    D.pullTest h (dx i φ) = dx i (D.pullTest h φ) := D.pullTest_line h φ _

theorem pullTest_dt (φ : D.Test (a+h) (b+h)) :
    D.pullTest h (dt φ) = dt (D.pullTest h φ) := D.pullTest_line h φ _

theorem pullTest_lap (φ : D.Test (a+h) (b+h)) :
    D.pullTest h (lap φ) = lap (D.pullTest h φ) := by
  simp only [lap, map_sum, D.pullTest_dx]

def shiftPressure : D.Pressure a b →L[ℝ] D.Pressure (a+h) (b+h) :=
  (D.pullTest h).precompCompactConvergenceCLM ℝ

theorem shiftPressure_apply (p : D.Pressure a b) (φ : D.Test (a+h) (b+h)) :
    D.shiftPressure h p φ = p (D.pullTest h φ) := rfl

end Domain
end
end NavierStokes
