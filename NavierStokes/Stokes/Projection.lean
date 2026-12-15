module

public import NavierStokes.Stokes.Balance
public import NavierStokes.Energy.WeakPaths
import Mathlib.Tactic.Linarith

/-!
# Convergence of the projected loads

The mass embedding need not be dense. Project an arbitrary load to
the closure of its range first. This preserves every variational test
and yields strong convergence of the spectral truncations in time.
-/

@[expose] public section

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology

noncomputable section

namespace NavierStokes.Stokes

open Energy Energy.Galerkin

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {i : V →L[ℝ] H} {a b : ℝ} {f : ℝ → H}


def solenoidal (i : V →L[ℝ] H) : H →L[ℝ] H :=
  (LinearMap.range i.toLinearMap).topologicalClosure.starProjection

theorem solenoidal_mem (i : V →L[ℝ] H) (y : H) :
    solenoidal i y ∈ closure (range i) :=
  (LinearMap.range i.toLinearMap).topologicalClosure.starProjection_apply_mem y

theorem solenoidal_test (i : V →L[ℝ] H) (z : V) (y : H) :
    ⟪i z, solenoidal i y⟫ = ⟪i z, y⟫ := by
  have hm : i z ∈ (LinearMap.range i.toLinearMap).topologicalClosure :=
    (LinearMap.range i.toLinearMap).le_topologicalClosure ⟨z,rfl⟩
  have h := Submodule.starProjection_inner_eq_zero y _ hm
  rw [inner_sub_left,sub_eq_zero] at h
  rw [real_inner_comm (solenoidal i y),real_inner_comm y]
  exact h.symm

variable [CompleteSpace V] (hc : IsCompactOperator i) (hi : Function.Injective i)

include hi in
theorem project_tendsto {y : H} (hy : y ∈ closure (range i)) :
    Tendsto (fun n => projectH hc n y) atTop (𝓝 y) :=
  (makeFrame hc hi).approx y hy

include hi in
theorem project_L2 (hf : MemLp f 2 (timeMeasure a b))
    (hr : ∀ᵐ t ∂timeMeasure a b, f t ∈ closure (range i)) :
    Tendsto (fun n => (hf.continuousLinearMap_comp (projectH hc n)).toLp _)
      atTop (𝓝 (hf.toLp _)) := by
  have hmem (n : ℕ) := (hf.continuousLinearMap_comp (projectH hc n)).sub hf
  have hsq : MemLp f (↑(2 : ℕ)) (timeMeasure a b) := by simpa
  have h : Tendsto (fun n => ∫ t, ‖projectH hc n (f t) - f t‖ ^ 2 ∂timeMeasure a b)
      atTop (𝓝 (∫ _ : ℝ, (0 : ℝ) ∂timeMeasure a b)) := by
    apply tendsto_integral_of_dominated_convergence (fun t => 4 * ‖f t‖ ^ 2)
    · intro n
      exact (hmem n).aestronglyMeasurable.norm.pow 2
    · exact (hsq.integrable_norm_pow (by decide)).const_mul 4
    · intro n
      exact ae_of_all _ fun t => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        have hp : ‖projectH hc n (f t)‖ ≤ ‖f t‖ := (makeFrame hc hi).data_norm n (f t)
        exact (pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans
          (add_le_add_left hp _)) 2).trans (by nlinarith)
    · filter_upwards [hr] with t ht
      simpa using ((project_tendsto hc hi ht).sub (tendsto_const_nhds (x := f t))).norm.pow 2
  rw [integral_zero] at h
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hs := h.sqrt
  rw [Real.sqrt_zero] at hs
  apply hs.congr
  intro n
  rw [← MemLp.toLp_sub,← Real.sqrt_sq (norm_nonneg _),norm_toLp_sq_eq_integral]
  rfl

end NavierStokes.Stokes
