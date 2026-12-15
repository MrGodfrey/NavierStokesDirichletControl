module

public import NavierStokes.Layers.CollarTail
public import NavierStokes.Layers.CollarHarmonic
public import NavierStokes.Layers.CollarError

/-! # From the input profile to the solenoidal layer of §4.1 -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

namespace NavierStokes.Domain.TailProfile

open Layers

variable {d : ℕ} {D : Domain d} {F : ℝ → Point d → Point d}
  (h : DominatedProfile F)
  (ht : ∀ z, 0 ≤ z → ∀ y ∈ frontier D.carrier, ⟪D.normal y,F z y⟫ = 0)
  {z δ : ℝ} {y : Point d}

def ofField : D.TailProfile where
  field := F
  tail := primitiveAtTop F
  smooth := h.smooth
  regular := h.primitive_smooth
  tangent := ht
  tail_tangent z hz y hy := by
    let L := innerSL ℝ (D.normal y)
    have hi := (h.integrable y).mono_set (Ioi_subset_Ioi hz)
    rw [h.primitive_eq hz]
    change L (∫ s in Ioi z, F s y) = 0
    rw [← L.integral_comp_comm hi]
    exact integral_eq_zero_of_ae ((ae_restrict_mem measurableSet_Ioi).mono fun _ hs =>
      ht _ (hz.trans (le_of_lt hs)) _ hy)
  radial z _ y _ := h.primitive_deriv z y

theorem ofField_tail (hz : 0 ≤ z) (y : Point d) :
    (ofField h ht).tail z y = ∫ s in Ioi z, F s y := h.primitive_eq hz y

theorem ofField_Q (hz : 0 ≤ z) (y : Point d) :
    (ofField h ht).Q z y = ∫ s in Ioi z, D.surfaceDiv (F s) y := by
  obtain ⟨hi,he⟩ := h.primitive_fderiv hz y
  let L (i : Fin d) := EuclideanSpace.proj (𝕜 := ℝ) i ∘L
    ContinuousLinearMap.apply ℝ (Point d) (D.wallAxis i y)
  change D.surfaceDiv (primitiveAtTop F z) y = _
  unfold surfaceDiv
  rw [he]
  change _ = ∫ s in Ioi z, ∑ i, L i (fderiv ℝ (F s) y)
  rw [integral_finsetSum _ (fun i _ => (L i).integrable_comp hi)]
  exact Finset.sum_congr rfl fun i _ => ((L i).integral_comp_comm hi).symm

theorem ofField_truncate (T : D.TubeWidth) (hδ : 0 < δ) (hy : y ∈ frontier D.carrier) :
    (∫ s in Ioi 0, (T.truncate (ofField h ht) δ).field s y) = ∫ s in Ioi 0, F s y := by
  rw [T.truncate_tail_integral _ hδ le_rfl hy,ofField_tail _ _ le_rfl,
    mul_zero,show T.cutoff 0 = 1 from T.cutoff.eventuallyEq_one.self_of_nhds,one_smul]

theorem ofField_trace (T : D.TubeWidth) (δ : ℝ) (hy : y ∈ frontier D.carrier) :
    T.solenoidal (ofField h ht) δ y =
      F 0 y + (δ * ∫ s in Ioi 0, D.surfaceDiv (F s) y) • T.inward y := by
  rw [T.solenoidal_wall _ δ hy,ofField_Q _ _ le_rfl]
  rfl

include h ht in
theorem ofField_flux [NeZero d] :
    (∫ y, (∫ s in Ioi 0, D.surfaceDiv (F s) y) ∂D.surface) = 0 := by
  simp_rw [← ofField_Q h ht le_rfl]
  exact (ofField h ht).integral_Q_zero

theorem ofField_corrected [NeZero d] (T : D.TubeWidth) (hδ : 0 < δ) :
    D.SmoothSolenoidal (T.corrected (ofField h ht) δ) ∧
    ∀ y ∈ frontier D.carrier, ⟪D.normal y,T.corrected (ofField h ht) δ y⟫ = 0 :=
  ⟨T.corrected_solenoidal _ hδ,fun _ hy => T.corrected_tangent _ δ hy⟩

end NavierStokes.Domain.TailProfile
