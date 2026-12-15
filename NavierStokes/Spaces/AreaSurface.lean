module

public import NavierStokes.Spaces.AreaIntegral
public import NavierStokes.Spaces.Trace
import Mathlib.Tactic.Positivity

/-!
# Surface measure in graph coordinates

Our domain surface measure and normalized Euclidean Hausdorff measure
differ by a single positive scalar depending only on ambient dimension.
This accounts for the normalization in Domain.surface without fixing
any direction or chart.
-/

@[expose] public section

namespace NavierStokes.Area

open MeasureTheory Set Module
open scoped ContDiff NNReal ENNReal

noncomputable section

def haarScale (n : ℕ) : ℝ≥0 :=
  Measure.addHaarScalarFactor (volume : Measure (Point n)) μH[(n : ℝ)]

def surfaceScale (d : ℕ) : ℝ≥0 :=
  (if d = 3 then (Real.pi / 4).toNNReal else 1) / haarScale (d-1)

theorem haarScale_pos (n : ℕ) : 0 < haarScale n :=
  pos_iff_ne_zero.mpr (Measure.addHaarScalarFactor_volume_hausdorffMeasure_ne_zero n)

theorem surfaceScale_pos (d : ℕ) : 0 < surfaceScale d := by
  apply div_pos _ (haarScale_pos _)
  split
  · exact Real.toNNReal_pos.mpr (by positivity)
  · exact one_pos

variable {d : ℕ} (D : Domain d)

theorem surface_eq [NeZero d] :
    D.surface = (surfaceScale d : ℝ≥0∞) • (μHE[d-1]).restrict (frontier D.carrier) := by
  have h : (↑(d-1) : ℝ) = (d:ℝ) - 1 := by
    rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr (NeZero.ne d)), Nat.cast_one]
  rw [Domain.surface,Measure.euclideanHausdorffMeasure_def,Measure.restrict_smul,
    ENNReal.smul_def,smul_smul,← ENNReal.coe_mul]
  change _ = (↑(surfaceScale d * haarScale (d-1)) : ℝ≥0∞) •
    μH[((d-1 : ℕ) : ℝ)].restrict (frontier D.carrier)
  rw [surfaceScale,div_mul_cancel₀ _ (haarScale_pos _).ne',h]
  split <;> simp [ENNReal.ofReal]

theorem restrict_surface [NeZero d] {s : Set (Point d)} (hs : s ⊆ frontier D.carrier) :
    D.surface.restrict s = (surfaceScale d : ℝ≥0∞) • (μHE[d-1]).restrict s := by
  rw [surface_eq, Measure.restrict_smul, Measure.restrict_restrict_of_subset hs]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {F : E → Point d} {U : Set E}
  {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]

theorem integral_surface [NeZero d] (hdim : finrank ℝ E = d-1)
    (ho : IsOpen U) (hs : ContDiffOn ℝ ∞ F U) (hi : InjOn F U)
    (hd : ∀ x ∈ U, Function.Injective (fderiv ℝ F x))
    (hw : MapsTo F U (frontier D.carrier)) (g : Point d → B) :
    (∫ y in F '' U, g y ∂D.surface) =
      (surfaceScale d : ℝ) • ∫ x in U, (fderiv ℝ F x).toLinearMap.normDet • g (F x) := by
  rw [restrict_surface D hw.image_subset, integral_smul_measure, ENNReal.coe_toReal,
    ← hdim, integral_image ho hs hi hd]

theorem integrable_surface_iff [NeZero d] (hdim : finrank ℝ E = d-1)
    (ho : IsOpen U) (hs : ContDiffOn ℝ ∞ F U) (hi : InjOn F U)
    (hd : ∀ x ∈ U, Function.Injective (fderiv ℝ F x))
    (hw : MapsTo F U (frontier D.carrier)) (g : Point d → B) :
    IntegrableOn g (F '' U) D.surface ↔
      IntegrableOn (fun x => (fderiv ℝ F x).toLinearMap.normDet • g (F x)) U := by
  rw [IntegrableOn, restrict_surface D hw.image_subset,
    integrable_smul_measure (ENNReal.coe_ne_zero.mpr (surfaceScale_pos d).ne')
      ENNReal.coe_ne_top, ← hdim]
  exact integrable_image_iff ho hs hi hd g

end
end NavierStokes.Area
