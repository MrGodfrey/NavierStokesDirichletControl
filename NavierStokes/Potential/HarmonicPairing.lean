module

public import NavierStokes.Potential.HarmonicShift
public import NavierStokes.Potential.HarmonicFamily
import Mathlib.Tactic.Linarith

/-!
# A harmonic family of pairings with translated tests

Translate a test together with all its derivatives, inside a common
compact subset of the open set. Distributional harmonicity directly
yields the scalar Laplace equation on the translation parameter.
-/

@[expose] public section

open Set Filter Topology TopologicalSpace Metric
open scoped Distributions

noncomputable section

namespace NavierStokes.Potential

variable {d : ℕ} {U : Opens (Point d)} {K : Compacts (Point d)}
    (hK : (K : Set (Point d)) ⊆ U) (T : 𝓓'(U, ℝ))
    {x : Point d} {φ : 𝓓(U, ℝ)}

def translated (φ : 𝓓(U, ℝ)) (x : Point d) : 𝓓(U, ℝ) :=
  TestFunction.ofSupportedInCLM ℝ hK (shift K φ x)

theorem translated_coe (h : Fits K φ x) : ⇑(translated hK φ x) = fun y => φ (y + x) :=
  shift_coe h

theorem translated_support (h : Fits K φ x) :
    tsupport (translated hK φ x) ⊆ (fun y => y + x) ⁻¹' tsupport φ := by
  rw [translated_coe hK h]
  exact tsupport_comp_subset_preimage φ (continuous_id.add continuous_const)

theorem translated_zero (h : Fits K φ 0) : translated hK φ 0 = φ := by
  ext y
  simp only [translated_coe hK h, add_zero]

theorem translated_partial (h : Fits K φ x) (v : Point d) :
    translated hK (partialTest v φ) x = partialTest v (translated hK φ x) := by
  ext y
  simp only [translated_coe hK (h.partialTest v), partialTest_coe,
    translated_coe hK h, fderiv_comp_add_right]

theorem translated_linear (h : Fits K φ x) (v : Point d) :
    T (translated hK (partialTest v φ) x) =
      ∑ i, v i * T (translated hK (partialTest (axis i) φ) x) := by
  simp only [translated_partial hK h]
  have he : partialTest v (translated hK φ x) =
      ∑ i, v i • partialTest (axis i) (translated hK φ x) := by
    ext y
    simp only [partialTest_coe]
    conv_lhs => rw [← Domain.sum_axis v, map_sum]
    simp only [map_smul, sum_apply, smul_apply, partialTest_coe]
  rw [he, map_sum]
  simp only [map_smulₛₗ, RingHom.id_apply, smul_eq_mul]

theorem translated_deriv (h : ∀ᶠ z in 𝓝 x, Fits K φ z) (v : Point d) :
    HasDerivAt (fun t : ℝ => T (translated hK φ (x + t • v)))
      (T (translated hK (partialTest v φ) x)) 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  let A : 𝓓_{K}(Point d, ℝ) →L[ℝ] 𝓓(U, ℝ) := TestFunction.ofSupportedInCLM ℝ hK
  have he := (T.continuous.comp A.continuous).continuousAt.tendsto.comp (shift_slope h v)
  refine he.congr' (Eventually.of_forall fun t => ?_)
  simp only [Function.comp_def, map_smul A, map_sub A, zero_add, zero_smul, add_zero]
  exact (map_smul T t⁻¹ (A (shift K φ (x + t • v)) - A (shift K φ x))).trans
    (congrArg (fun q : ℝ => t⁻¹ • q) (map_sub T _ _))

variable {c : Point d} {r R : ℝ}

/-- Restrict the test family to a ball small enough to leave room to translate. -/
def SmallTest (U : Opens (Point d)) (c : Point d) (r : ℝ) :=
  {φ : 𝓓(U, ℝ) // tsupport φ ⊆ closedBall c r}

def SmallTest.partial (v : Point d) (j : SmallTest U c r) : SmallTest U c r :=
  ⟨partialTest v j.val, (partialTest_support v j.val).trans j.property⟩

theorem SmallTest.fits (h : closedBall c (r + 3 * R) ⊆ (K : Set (Point d)))
    (j : SmallTest U c r) (hx : ‖x‖ < 3 * R) : Fits K j.val x := by
  intro y hy
  have h₁ := mem_closedBall.mp (j.property hy)
  have h₂ := dist_triangle y (y + x) c
  rw [dist_self_add_right] at h₂
  exact h (mem_closedBall.mpr (by linarith))

theorem translated_harmonic (h : closedBall c (r + 3 * R) ⊆ (K : Set (Point d)))
    (hΔ : ∀ φ : 𝓓(U, ℝ), T (∑ i : Fin d, partialTest (axis i) (partialTest (axis i) φ)) = 0) :
    HarmonicFamily (fun j : SmallTest U c r => fun x => T (translated hK j.val x))
      SmallTest.partial R := by
  have hf (j : SmallTest U c r) (x : Point d) (hx : ‖x‖ < 3 * R) :
      ∀ᶠ z in 𝓝 x, Fits K j.val z := by
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hx] with z hz
    exact SmallTest.fits h j hz
  refine ⟨?_, fun j x v hx => translated_deriv hK T (hf j x hx) v,
    fun j x v hx => translated_linear hK T (SmallTest.fits h j hx) v, ?_⟩
  · intro j x hx
    let A : 𝓓_{K}(Point d, ℝ) →L[ℝ] 𝓓(U, ℝ) := TestFunction.ofSupportedInCLM ℝ hK
    exact (T.continuous.comp A.continuous).continuousAt.comp (shift_continuousAt (hf j x hx))
  · intro j x hx
    have he := hΔ (translated hK j.val x)
    rw [map_sum] at he
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) he
    change T (translated hK (partialTest (axis i) (partialTest (axis i) j.val)) x) = _
    have hfit := SmallTest.fits h j hx
    rw [translated_partial hK (hfit.partialTest _), translated_partial hK hfit]

end NavierStokes.Potential
