module

public import NavierStokes.Pressure.Chain
public import NavierStokes.Pressure.Localize

/-!
# A spatial divergence inverse on arbitrary connected cylinders

The construction works in every dimension and for all bounded smooth
domains of the project, with no restriction on topology. Keep a single
unit density throughout the cylinder. On every fixed compact input
support, the vector-valued lifting is continuous and linear in the
test-function topology. This local form suffices for distributional
pressure recovery and avoids requiring a global finite cover of the
open domain by interior balls.
-/

@[expose] public section

namespace NavierStokes.Pressure

noncomputable section

open TopologicalSpace MeasureTheory Set
open scoped ContDiff Distributions

variable {d : ℕ} {a b : ℝ} {D : Domain d} {K : Compacts (SpaceTime d)}

theorem cell_cover (hK : (K : Set (SpaceTime d)) ⊆ D.cylinder a b) :
    (K : Set (SpaceTime d)) ⊆ ⋃ B : Cell D,
      (cylinder (interval a b) B.center B.radius : Set (SpaceTime d)) := by
  intro z hz
  obtain ⟨B,hB⟩ := cell_at (D := D) (x := z.2) (hK hz).2
  exact mem_iUnion.mpr ⟨B,(hK hz).1,hB⟩

/-- A summand localized with a smooth cutoff. Moving its slice mass
to the common anchor is included in this operator. -/
theorem solve_piece (K : Compacts (SpaceTime d)) (B A : Cell D)
    {χ : SpaceTime d → ℝ} (hd : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (hs : tsupport χ ⊆ cylinder (interval a b) B.center B.radius) :
    ∃ L : Fin d → 𝓓_{K}(SpaceTime d, ℝ) →L[ℝ] D.Test a b,
      ∀ (φ : 𝓓_{K}(SpaceTime d, ℝ)) (z : SpaceTime d),
        (∑ i, Domain.dx i (L i φ) z) =
          φ z * χ z - A.ρ z.2 * sliceMass (⇑φ * χ) z.1 := by
  let T : Compacts (SpaceTime d) := ⟨tsupport χ, hc⟩
  obtain ⟨M,hM⟩ := solve_to_anchor (K := T) B A hs
  let P := localize K (L := T) hd (Subset.refl _)
  exact ⟨fun i => M i ∘L P, fun φ z => hM (P φ) z⟩

theorem split_test {ι : Type*} (s : Finset ι) (χ : ι → SpaceTime d → ℝ)
    (hχ : ∀ z ∈ K, ∑ i ∈ s, χ i z = 1) (φ : 𝓓_{K}(SpaceTime d, ℝ))
    (z : SpaceTime d) : ∑ i ∈ s, φ z * χ i z = φ z := by
  rw [← Finset.mul_sum]
  by_cases hz : z ∈ K
  · rw [hχ z hz, mul_one]
  · rw [show φ z = 0 from φ.zero_on_compl hz, zero_mul]

theorem split_mass {ι : Type*} (s : Finset ι) (χ : ι → SpaceTime d → ℝ)
    (hd : ∀ i, Continuous (χ i))
    (hχ : ∀ z ∈ K, ∑ i ∈ s, χ i z = 1) (φ : 𝓓_{K}(SpaceTime d, ℝ))
    (t : ℝ) : ∑ i ∈ s, sliceMass (⇑φ * χ i) t = sliceMass φ t := by
  have hi (i : ι) (_ : i ∈ s) : Integrable (fun y => (⇑φ * χ i) (t,y)) :=
    slice_integrable φ.hasCompactSupport.mul_right (φ.contDiff.continuous.mul (hd i)) t
  unfold sliceMass
  rw [← integral_finsetSum s hi]
  simp only [Pi.mul_apply, split_test s χ hχ φ]

/-- The common gauge permits summation before applying the functional.
No zero-mass hypothesis is imposed on individual pieces. -/
theorem divergence_inverse (A : Cell D) (hK : (K : Set (SpaceTime d)) ⊆ D.cylinder a b) :
    ∃ L : Fin d → 𝓓_{K}(SpaceTime d, ℝ) →L[ℝ] D.Test a b,
      ∀ (φ : 𝓓_{K}(SpaceTime d, ℝ)) (z : SpaceTime d),
        (∑ i, Domain.dx i (L i φ) z) = φ z - A.ρ z.2 * sliceMass φ z.1 := by
  let U (B : Cell D) : Opens (SpaceTime d) := cylinder (interval a b) B.center B.radius
  obtain ⟨s,χ,N,_,hKN,hχ,hone⟩ :=
    finite_smooth_partition (fun B => (U B : Set (SpaceTime d))) (fun B => (U B).isOpen)
      K.isCompact (cell_cover hK)
  have he (z : SpaceTime d) (hz : z ∈ K) := hone z (hKN hz)
  choose L hL using fun B : Cell D =>
    solve_piece K B A (hχ B).1 (hχ B).2.1 (hχ B).2.2.1
  refine ⟨fun i => ∑ B ∈ s, L B i, fun φ z => ?_⟩
  have hs (i : Fin d) :
      Domain.dx i ((∑ B ∈ s, L B i) φ) z = ∑ B ∈ s, Domain.dx i (L B i φ) z := by
    simp only [Domain.dx, sum_apply, map_sum]
  simp only [hs]
  rw [Finset.sum_comm]
  simp only [hL, Finset.sum_sub_distrib]
  rw [split_test s χ he φ, ← Finset.mul_sum, split_mass s χ (fun B => (hχ B).1.continuous) he φ]

end
end NavierStokes.Pressure
