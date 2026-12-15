module

public import NavierStokes.Spaces.Sobolev
public import Mathlib.MeasureTheory.Function.Holder
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator

/-!
# Closedness of the weak gradient graph

Pairing with each fixed test function is continuous by the L² Hölder
pairing. Thus the weak gradient graph is an intersection of closed kernels.
The argument works for Banach-valued fields on the open domain and requires
no topology on the space of distributions beyond its definition.
-/

@[expose] public section

open MeasureTheory
open scoped Distributions

noncomputable section

namespace NavierStokes.Domain

variable {d : ℕ} (D : Domain d)

theorem test_memLp (φ : 𝓓(D.region, ℝ)) : MemLp φ 2 D.bulk :=
  φ.continuous.memLp_of_hasCompactSupport φ.hasCompactSupport

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Evaluation against a scalar test function is a bounded linear map on
the space of L² classes, with the same Banach target as the field. -/
def testPairing (φ : 𝓓(D.region, ℝ)) : D.Bulk E →L[ℝ] E :=
  (ContinuousLinearMap.lsmul ℝ ℝ (E := E)).lpPairing D.bulk 2 2 ((D.test_memLp φ).toLp φ)

theorem testPairing_integral (φ : 𝓓(D.region, ℝ)) (u : D.Bulk E) :
    D.testPairing φ u = ∫ x, φ x • u x ∂D.bulk := by
  rw [testPairing, ContinuousLinearMap.lpPairing_eq_integral]
  apply integral_congr_ae
  filter_upwards [(D.test_memLp φ).coeFn_toLp] with x hx
  rw [hx]
  rfl

/-- The integral defining the distribution on the whole ambient space
equals the restricted pairing because the test vanishes outside the domain. -/
theorem testPairing_apply (φ : 𝓓(D.region, ℝ)) (u : D.Bulk E) :
    D.testPairing φ u = D.toDistribution u φ := by
  rw [testPairing_integral]
  change (∫ x in D.carrier, φ x • u x) = Distribution.ofFun D.region u volume ⊤ φ
  rw [Distribution.ofFun_apply (D.locallyIntegrable u)]
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  have hφ : φ x = 0 := φ.zero_on_compl hx
  rw [hφ, zero_smul]

theorem continuous_toDistribution_apply (φ : 𝓓(D.region, ℝ)) :
    Continuous (fun u : D.Bulk E => D.toDistribution u φ) := by
  simp_rw [← D.testPairing_apply φ]
  exact (D.testPairing φ).continuous

/-- The defect of the weak derivative identity in direction `i` at `φ`. -/
def gradientTest (i : Fin d) (φ : 𝓓(D.region, ℝ)) : D.Jet E →L[ℝ] E :=
  -(D.testPairing (TestFunction.lineDerivCLM ℝ (axis i) φ) ∘L
      WithLp.fstL 2 ℝ (D.Bulk E) (D.Derivs E)) -
    D.testPairing φ ∘L PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin d => D.Bulk E) i ∘L
      WithLp.sndL 2 ℝ (D.Bulk E) (D.Derivs E)

theorem gradientTest_apply (i : Fin d) (φ : 𝓓(D.region, ℝ)) (z : D.Jet E) :
    D.gradientTest i φ z =
      Distribution.lineDerivCLM (axis i) (D.toDistribution z.fst) φ -
        D.toDistribution (z.snd i) φ := by
  change -D.testPairing (TestFunction.lineDerivCLM ℝ (axis i) φ) z.fst -
    D.testPairing φ (z.snd i) = _
  rw [testPairing_apply, testPairing_apply, Distribution.lineDerivCLM_apply]

theorem mem_gradientGraph_iff (z : D.Jet E) :
    z ∈ D.gradientGraph E ↔ ∀ i φ, D.gradientTest i φ z = 0 := by
  change D.HasGrad z.fst z.snd ↔ _
  simp_rw [D.gradientTest_apply, sub_eq_zero]
  constructor
  · intro hz i φ
    rw [hz i]
  · intro h i
    ext φ
    exact h i φ

variable (E)

theorem gradientGraph_isClosed : IsClosed (D.gradientGraph E : Set (D.Jet E)) := by
  have h : (D.gradientGraph E : Set (D.Jet E)) =
      ⋂ i, ⋂ φ, ((D.gradientTest (E := E) i φ).toLinearMap.ker : Set (D.Jet E)) := by
    ext z
    simp only [SetLike.mem_coe, D.mem_gradientGraph_iff, Set.mem_iInter, LinearMap.mem_ker]
    rfl
  rw [h]
  exact isClosed_iInter fun i => isClosed_iInter fun φ =>
    (D.gradientTest (E := E) i φ).isClosed_ker

instance gradientGraph_complete : CompleteSpace (D.gradientGraph E) :=
  completeSpace_coe_iff_isComplete.mpr (D.gradientGraph_isClosed E).isComplete

end NavierStokes.Domain
