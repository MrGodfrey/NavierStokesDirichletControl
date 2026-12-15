module

public import NavierStokes.Spaces.WhitneySide
public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import Mathlib.Topology.Algebra.Support

/-! # Convergence and boundary values of the reflected series -/

@[expose] public section

open Set Filter
open scoped ContDiff Topology

noncomputable section

namespace NavierStokes.Whitney

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F}

theorem compact_fderivWithin (hc : HasCompactSupport f) (s : Set E) :
    HasCompactSupport (fderivWithin ℝ f s) := by
  apply HasCompactSupport.of_support_subset_isCompact hc
  intro x hx
  by_contra h
  have he := notMem_tsupport_iff_eventuallyEq.mp h
  apply hx
  have H : f =ᶠ[𝓝[s] x] Function.const E (0 : F) := he.filter_mono nhdsWithin_le_nhds
  rw [H.fderivWithin_eq he.self_of_nhds,fderivWithin_const]
  rfl

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
theorem compact_bound {s : Set E} (hs : IsClosed s) (hc : HasCompactSupport f)
    (hf : ContinuousOn f s) : ∃ C : ℝ, ∀ x ∈ s, ‖f x‖ ≤ C := by
  obtain ⟨M,hM⟩ := (hc.inter_right hs).exists_bound_of_continuousOn (hf.mono inter_subset_right)
  refine ⟨max M 0,?_⟩
  intro x hx
  by_cases h : x ∈ tsupport f
  · exact (hM x ⟨h,hx⟩).trans (le_max_left _ _)
  · rw [image_eq_zero_of_notMem_tsupport h,norm_zero]
    exact le_max_right _ _

namespace Side

variable (S : Side E) (k : ℕ)

def series (f : E → F) (x : E) : F := ∑' i, weight k i • f (S.reflect i x)

def extension (f : E → F) (x : E) : F :=
  if S.l x ≤ S.c then f x else S.series k f x

theorem extension_lower (f : E → F) : EqOn (S.extension k f) f S.lower :=
  fun _ h => ite_eq_left h.2

theorem extension_upper (f : E → F) : EqOn (S.extension k f) (S.series k f) S.upper := by
  intro x hx
  unfold extension
  split
  · rename_i h
    have he (i : Idx) : S.reflect i x = x := by simp [reflect,le_antisymm h hx.2]
    simp only [series,he,(weight_summable k).tsum_smul_const,weight_sum,one_smul]
  · rfl

variable [CompleteSpace F]

theorem series_summable (hc : HasCompactSupport f) (hf : ContinuousOn f S.lower)
    {x : E} (hx : x ∈ S.upper) : Summable (fun i => weight k i • f (S.reflect i x)) := by
  obtain ⟨M,hM⟩ := compact_bound S.lower_closed hc hf
  refine Summable.of_norm_bounded ((weight_norm_summable k).mul_right M) fun i => ?_
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (hM _ (S.reflect_maps i hx)) (norm_nonneg _)

theorem series_continuous (hc : HasCompactSupport f) (hf : ContinuousOn f S.lower) :
    ContinuousOn (S.series k f) S.upper := by
  obtain ⟨M,hM⟩ := compact_bound S.lower_closed hc hf
  apply continuousOn_tsum _ ((weight_norm_summable k).mul_right M)
  · intro i x hx
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (hM _ (S.reflect_maps i hx)) (norm_nonneg _)
  · intro i
    exact continuousOn_const.smul (hf.comp (fun x _ =>
      (S.reflect_hasFDerivAt i x).continuousAt.continuousWithinAt) (S.reflect_maps i))

end Side
end NavierStokes.Whitney
