module

public import NavierStokes.Equations.Restrict
public import NavierStokes.Spaces.EnlargeTrace

/-! # Restriction of the distributional equation to the original domain

Only the values of the force on the original open cylinder are needed.
Pressure is restricted by transposition of the test space inclusion.
-/

@[expose] public section

open Set Filter MeasureTheory
open scoped RealInnerProductSpace Distributions

noncomputable section

namespace NavierStokes.Domain.Enlargement

variable {d : ℕ} {D : Domain d} {Γ : Set (Point d)} (h : D.Enlargement Γ)
variable {a b : ℝ} {u : h.G.Path} {f g : Force d}

theorem cylinder_le (a b : ℝ) : D.cylinder a b ≤ h.G.cylinder a b :=
  prod_mono Subset.rfl h.sub

def includeTest : D.Test a b →L[ℝ] h.G.Test a b := TestFunction.monoCLM ℝ

def restrictPressure : h.G.Pressure a b →L[ℝ] D.Pressure a b :=
  h.includeTest.precompCompactConvergenceCLM ℝ

theorem includeTest_coe (φ : D.Test a b) : ⇑(h.includeTest φ) = ⇑φ := by
  rw [includeTest,TestFunction.monoCLM_apply,ite_eq_left ⟨le_rfl,h.cylinder_le a b⟩]

theorem includeTest_dx (i : Fin d) (φ : D.Test a b) :
    h.includeTest (dx i φ) = dx i (h.includeTest φ) := by
  apply TestFunction.ext
  intro y
  rw [h.includeTest_coe,dx,dx,TestFunction.lineDerivCLM_apply,
    TestFunction.lineDerivCLM_apply,h.includeTest_coe]

theorem includeTest_dt (φ : D.Test a b) :
    h.includeTest (dt φ) = dt (h.includeTest φ) := by
  apply TestFunction.ext
  intro y
  rw [h.includeTest_coe,dt,dt,TestFunction.lineDerivCLM_apply,
    TestFunction.lineDerivCLM_apply,h.includeTest_coe]

theorem includeTest_lap (φ : D.Test a b) :
    h.includeTest (lap φ) = lap (h.includeTest φ) := by
  simp only [lap,map_sum,includeTest_dx]

theorem restrictPressure_apply (p : h.G.Pressure a b) (φ : D.Test a b) :
    h.restrictPressure p φ = p (h.includeTest φ) := rfl

theorem tested_restrict (u : h.G.Path) (hfg : EqOn f g (D.cylinder a b))
    (i : Fin d) (φ : D.Test a b) (t : ℝ) :
    tested (h.restrict ∘ u) g i φ t =ᵐ[D.bulk] tested u f i (h.includeTest φ) t := by
  filter_upwards [h.restrict_ae (u t),ae_restrict_mem D.isOpen.measurableSet] with x he hx
  by_cases ht : t ∈ Ioo a b
  · have hf := hfg (show (t,x) ∈ D.cylinder a b from ⟨ht,hx⟩)
    simp only [tested,Function.comp_apply,← h.includeTest_dt,← h.includeTest_dx,
      ← h.includeTest_lap,h.includeTest_coe,he,hf]
  rw [tested_zero_outside ht,tested_zero_outside ht]

theorem tested_include_zero (u : h.G.Path) (f : Force d) (i : Fin d)
    (φ : D.Test a b) (t : ℝ) {x : Point d} (hx : x ∉ D.carrier) :
    tested u f i (h.includeTest φ) t x = 0 := by
  have hz (ψ : D.Test a b) : ψ (t,x) = 0 :=
    image_eq_zero_of_notMem_tsupport fun h => hx (ψ.tsupport_subset h).2
  simp [tested,← h.includeTest_dt,← h.includeTest_dx,← h.includeTest_lap,h.includeTest_coe,hz]

theorem tested_restrict_integral (u : h.G.Path) (hfg : EqOn f g (D.cylinder a b))
    (i : Fin d) (φ : D.Test a b) (t : ℝ) :
    (∫ x, tested (h.restrict ∘ u) g i φ t x ∂D.bulk) =
      ∫ x, tested u f i (h.includeTest φ) t x ∂h.G.bulk := by
  refine (integral_congr_ae (h.tested_restrict u hfg i φ t)).trans ?_
  rw [← h.indicator_integral (tested u f i (h.includeTest φ) t)]
  congr 1
  apply indicator_eq_self.mpr
  exact fun x hx => by_contra fun hn => hx (h.tested_include_zero u f i φ t hn)

theorem restrict_momentum {p : h.G.Pressure a b} (hu : Momentum u f p)
    (hfg : EqOn f g (D.cylinder a b)) :
    Momentum (h.restrict ∘ u) g (h.restrictPressure p) := by
  intro i φ
  obtain ⟨hi,ht,he⟩ := hu i (h.includeTest φ)
  simp only [h.tested_restrict_integral u hfg,restrictPressure_apply,includeTest_dx]
  refine ⟨?_,ht,he⟩
  filter_upwards [hi] with t ht
  exact (ht.mono_measure h.bulk_le).congr (h.tested_restrict u hfg i φ t).symm

end NavierStokes.Domain.Enlargement
