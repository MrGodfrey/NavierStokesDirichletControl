module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Normed.Module.WeakDual

/-!
# Weak subsequences in real Hilbert spaces

Apply sequential Banach–Alaoglu to the dual of the separable closed
span of the given sequence, then transport convergence by the adjoint
of the inclusion. No separability hypothesis on the ambient space.
-/

@[expose] public section

open Set Filter TopologicalSpace InnerProductSpace
open scoped Topology RealInnerProductSpace

noncomputable section

namespace NavierStokes.Energy

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

theorem weak_inner_map {ι : Type*} {l : Filter ι} {f : ι → X} {u : X}
    (hf : ∀ z : X, Tendsto (fun i => ⟪z, f i⟫) l (𝓝 ⟪z, u⟫))
    (A : X →L[ℝ] Y) (z : Y) :
    Tendsto (fun i => ⟪z, A (f i)⟫) l (𝓝 ⟪z, A u⟫) := by
  simpa only [ContinuousLinearMap.adjoint_inner_left] using hf (A.adjoint z)

private theorem hilbert_weak_subseq_separable [SeparableSpace X] (f : ℕ → X)
    {C : ℝ} (hf : ∀ n, ‖f n‖ ≤ C) :
    ∃ (φ : ℕ → ℕ) (u : X), StrictMono φ ∧
      ∀ z : X, Tendsto (fun n => ⟪z, f (φ n)⟫) atTop (𝓝 ⟪z, u⟫) := by
  let g : ℕ → WeakDual ℝ X := fun n => StrongDual.toWeakDual (toDual ℝ X (f n))
  have h (n : ℕ) : g n ∈ WeakDual.toStrongDual ⁻¹' Metric.closedBall 0 C := by
    apply mem_closedBall_zero_iff.mpr
    change ‖toDual ℝ X (f n)‖ ≤ C
    rw [(toDual ℝ X).norm_map]
    exact hf n
  obtain ⟨u, _, φ, hφ, ht⟩ := WeakDual.isSeqCompact_closedBall ℝ X 0 C h
  obtain ⟨v, hv⟩ := (toDual ℝ X).surjective (WeakDual.toStrongDual u)
  refine ⟨φ, v, hφ, fun z => ?_⟩
  have he := ((WeakDual.eval_continuous (𝕜 := ℝ) z).tendsto u).comp ht
  change Tendsto (fun n => ⟪f (φ n), z⟫) atTop (𝓝 (WeakDual.toStrongDual u z)) at he
  rw [← hv] at he
  simp only [real_inner_comm _ z]
  exact he

theorem hilbert_weak_subseq (f : ℕ → X) {C : ℝ} (hf : ∀ n, ‖f n‖ ≤ C) :
    ∃ (φ : ℕ → ℕ) (u : X), StrictMono φ ∧
      ∀ z : X, Tendsto (fun n => ⟪z, f (φ n)⟫) atTop (𝓝 ⟪z, u⟫) := by
  let K := (Submodule.span ℝ (range f)).topologicalClosure
  have hs : IsSeparable (K : Set X) := (countable_range f).isSeparable.span.closure
  have : SeparableSpace K := hs.separableSpace
  have : CompleteSpace K := completeSpace_coe_iff_isComplete.mpr
    (Submodule.isClosed_topologicalClosure _).isComplete
  let g : ℕ → K := fun n => ⟨f n, subset_closure (Submodule.subset_span (mem_range_self n))⟩
  obtain ⟨φ, v, hφ, ht⟩ := hilbert_weak_subseq_separable g (C := C) hf
  exact ⟨φ, v.val, hφ, weak_inner_map ht K.subtypeL⟩

end NavierStokes.Energy
