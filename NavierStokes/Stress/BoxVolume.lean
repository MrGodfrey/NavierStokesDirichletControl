module

public import NavierStokes.Stress.BoxStress
public import NavierStokes.Stress.SmoothSpaceTime
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Tactic.FinCases

/-!
# Spacetime boxes and the Euclidean volume of a time slice

The normalized Euclidean volume in the manuscript agrees with the product
Lebesgue measure in the standard coordinates. The order here agrees with
the outermost-first convention used by BoxSystem.raw.
-/

@[expose] public section

namespace NavierStokes.Stress

noncomputable section

open Smooth Set MeasureTheory

namespace BoxVolume

abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

def point₂ (u v : ℝ) : Space 2 := WithLp.toLp 2 ![u, v]

def point₃ (u v z : ℝ) : Space 3 := WithLp.toLp 2 ![u, v, z]

theorem integral_pair (f : (Fin 2 → ℝ) → ℝ) (hf : Integrable f) :
    (∫ x, f x) = ∫ v : ℝ, ∫ u : ℝ, f ![u, v] := by
  have h := (volume_preserving_finTwoArrow ℝ).symm
  let F := f ∘ MeasurableEquiv.finTwoArrow.symm
  have hF : Integrable F ((volume : Measure ℝ).prod (volume : Measure ℝ)) :=
    (h.integrable_comp hf.aestronglyMeasurable).mpr hf
  rw [← h.integral_comp' f]
  exact integral_prod_symm F hF

theorem integral_two (f : Space 2 → ℝ) (hf : Integrable f) :
    (∫ x, f x) = ∫ v : ℝ, ∫ u : ℝ, f (point₂ u v) := by
  have h := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).symm
  rw [← h.integral_comp' f]
  exact integral_pair _ ((h.integrable_comp hf.aestronglyMeasurable).mpr hf)

theorem integral_three (f : Space 3 → ℝ) (hf : Integrable f) :
    (∫ x, f x) = ∫ z : ℝ, ∫ v : ℝ, ∫ u : ℝ, f (point₃ u v z) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0
  let t := MeasurableEquiv.toLp 2 (Fin 3 → ℝ)
  have ht := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)).symm
  have he := (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).symm
  let F := (f ∘ t) ∘ e.symm
  have hft : Integrable (f ∘ t) := (ht.integrable_comp hf.aestronglyMeasurable).mpr hf
  have hF : Integrable F ((volume : Measure ℝ).prod (volume : Measure (Fin 2 → ℝ))) :=
    (he.integrable_comp hft.aestronglyMeasurable).mpr hft
  calc
    _ = ∫ x : Fin 3 → ℝ, f (t x) := (ht.integral_comp' f).symm
    _ = ∫ x : ℝ × (Fin 2 → ℝ), F x := (he.integral_comp' (f ∘ t)).symm
    _ = ∫ y : Fin 2 → ℝ, ∫ u : ℝ, F (u, y) := integral_prod_symm F hF
    _ = ∫ z : ℝ, ∫ v : ℝ, ∫ u : ℝ, F (u, ![v,z]) :=
      integral_pair _ hF.integral_prod_right
    _ = _ := by
      have eq (u v z : ℝ) : F (u, ![v,z]) = f (point₃ u v z) := by
        change f (WithLp.toLp 2 (e.symm (u, ![v,z]))) = f (WithLp.toLp 2 ![u,v,z])
        congr 2
        funext i
        fin_cases i <;> rfl
      simp only [eq]

theorem integrable_slice {d : ℕ} {K : Set (SpaceTime d)} (hK : IsCompact K)
    {f : Smooth (SpaceTime d)} (hf : Supported K f) (t : ℝ) :
    Integrable (fun x : Space d => ev (t,x) f) := by
  have hc : Continuous (fun x : Space d => ev (t,x) f) :=
    (regular f).continuous.comp (continuous_const.prodMk continuous_id)
  apply hc.integrable_of_hasCompactSupport
  apply HasCompactSupport.intro (hK.image continuous_snd)
  intro x hx
  exact hf.off _ (fun ht => hx ⟨(t, x), ht, rfl⟩)

def system {d : ℕ} (w : Fin d → BoxWindow) (S : Set ℝ) (hS : IsClosed S) :
    BoxSystem (SpaceTime d) (Fin d) where
  a := spatialAxes d
  w := w
  K := (spatialAxes d).box w (Prod.fst ⁻¹' S)
  fits := (spatialAxes d).fits_box w (hS.preimage continuous_fst) (by
    intro x hx i u
    change (x.1 + (u - (spatialAxes d).coord i x) • (0 : ℝ)) ∈ S
    rw [smul_zero, add_zero]
    exact hx)

variable {d : ℕ} (w : Fin d → BoxWindow) {S : Set ℝ} (hS : IsClosed S)

theorem mem_system (x : SpaceTime d) :
    x ∈ (system w S hS).K ↔ x.1 ∈ S ∧ ∀ i, x.2 i ∈ Icc (w i).lo (w i).hi :=
  (spatialAxes d).mem_box w

theorem compact_system (hc : IsCompact S) : IsCompact (system w S hS).K := by
  let e := EuclideanSpace.equiv (Fin d) ℝ
  let X := Set.univ.pi (fun i => Icc (w i).lo (w i).hi)
  have hX : IsCompact X := isCompact_univ_pi (fun _ => isCompact_Icc)
  have h : (system w S hS).K = S ×ˢ (e.symm '' X) := by
    ext x
    rw [mem_system, mem_prod, e.symm.image_eq_preimage_symm]
    simp only [X, mem_preimage, Set.mem_pi, mem_univ, forall_const, ContinuousLinearEquiv.symm_symm]
    rfl
  rw [h]
  exact hc.prod (hX.image e.symm.continuous)

end BoxVolume
end
end NavierStokes.Stress
