module

public import NavierStokes.Stress.SmoothBalance
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Constructing the common cutoff inside the control cylinder

For a compact support K in an open set U, choose a compact neighborhood
T within U. Nonnegative smooth functions with supports equal to the
interior of T and the complement of K give a smooth quotient equal to
one on K. This chooses the new support before choosing any frequency.
-/

@[expose] public section

namespace NavierStokes.Stress

noncomputable section

open Smooth
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {I L : Type*} [Fintype I] [DecidableEq I] [Fintype L] [DecidableEq L]

theorem Smooth.cutoff {K U : Set E} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ T : Set E, IsCompact T ∧ K ⊆ T ∧ T ⊆ U ∧
      ∃ χ : Smooth E, Supported T χ ∧ ∀ x ∈ K, ev x χ = 1 := by
  let : ProperSpace E := FiniteDimensional.proper ℝ E
  obtain ⟨T, hT, hKT, hTU⟩ := exists_compact_between hK hU hKU
  obtain ⟨f, sf, df, rf⟩ := (isOpen_interior (s := T)).exists_contDiff_support_eq (n := ⊤)
  obtain ⟨g, sg, dg, rg⟩ := hK.isClosed.isOpen_compl.exists_contDiff_support_eq (n := ⊤)
  have nonzero (x : E) (hx : x ∈ K) : f x ≠ 0 := by
    change x ∈ Function.support f
    rw [sf]
    exact hKT hx
  have zero (x : E) (hx : x ∈ K) : g x = 0 := by
    by_contra h
    have : x ∈ Function.support g := h
    rw [sg] at this
    exact this hx
  have nz (x : E) : (f + g) x ≠ 0 := by
    by_cases hx : x ∈ K
    · rw [Pi.add_apply, zero x hx, add_zero]
      exact nonzero x hx
    have gne : g x ≠ 0 := by
      change x ∈ Function.support g
      rw [sg]
      exact hx
    have fp := (rf (Set.mem_range_self x)).1
    have gp := (rg (Set.mem_range_self x)).1
    exact (add_pos_of_nonneg_of_pos fp (lt_of_le_of_ne gp gne.symm)).ne'
  refine ⟨T, hT, hKT.trans interior_subset, hTU, ⟨f / (f + g), df.div (df.add dg) nz⟩, ?_, ?_⟩
  · apply supported_of_off hT.isClosed
    intro x hx
    have z : f x = 0 := by
      by_contra h
      have : x ∈ Function.support f := h
      rw [sf] at this
      exact hx (interior_subset this)
    change f x / (f x + g x) = 0
    rw [z, zero_div]
  · intro x hx
    change f x / (f x + g x) = 1
    rw [zero x hx, add_zero, div_self (nonzero x hx)]

theorem SmoothFrame.compactStress_inside {v : I} {κ : ℝ} (b : SmoothFrame E I L v κ)
    (a : Axes E I) {K U : Set E} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    (g : I → Smooth E) (hg : ∀ i, Supported K (g i))
    (M : I → I → Smooth E) (hM : ∀ i j, Supported K (M i j))
    (hs : ∀ i j, M i j = M j i)
    (hor : ∀ i, i ≠ v → (∑ j, a.d j (M i j)) = (-2 : ℝ) • g i) :
    ∃ T : Set E, IsCompact T ∧ K ⊆ T ∧ T ⊆ U ∧ CompactStress a v T g (WaveIndex L) := by
  obtain ⟨T, hT, hKT, hTU, χ, hχ, one⟩ := Smooth.cutoff hK hU hKU
  refine ⟨T, hT, hKT, hTU, b.compactStress a hT g (fun i => Set.Subset.trans (hg i) hKT)
    M (fun i j => Set.Subset.trans (hM i j) hKT) hs hor χ hχ ?_⟩
  intro i j
  apply Smooth.ext
  intro x
  rw [map_mul]
  by_cases hx : x ∈ K
  · rw [one x hx, one_mul]
  · rw [(hM i j).off x hx, mul_zero]

end
end NavierStokes.Stress
