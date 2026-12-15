module

public import NavierStokes.Spaces.WhitneySeries

/-! # The derivative of the Seeley series on a closed half-cylinder -/

@[expose] public section

open Set Filter
open scoped ContDiff Topology

noncomputable section

namespace NavierStokes.Whitney.Side

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  (S : Side E) (k : ℕ) {f : E → F} {g : E → E →L[ℝ] F}

def term (g : E → E →L[ℝ] F) (i : Idx) (x : E) : E →L[ℝ] F :=
  (weight k i • g (S.reflect i x)).comp S.tangent +
    (weight (k+1) i • g (S.reflect i x)).comp S.normal

theorem term_deriv (hd : ∀ y ∈ S.lower, HasFDerivWithinAt f (g y) S.lower y)
    (i : Idx) {x : E} (hx : x ∈ interior S.upper) :
    HasFDerivAt (fun y => weight k i • f (S.reflect i y)) (S.term k g i x) x := by
  have h := (hd _ (S.reflect_maps i (interior_subset hx))).comp x
    (S.reflect_hasFDerivAt i x).hasFDerivWithinAt (S.reflect_maps i)
  refine ((h.hasFDerivAt (mem_interior_iff_mem_nhds.mp hx)).const_smul (weight k i)).congr_fderiv ?_
  ext v
  simp [term,weight_succ,smul_add,mul_smul]

theorem term_bound (hc : HasCompactSupport g) (hg : ContinuousOn g S.lower) :
    ∃ b : Idx → ℝ, Summable b ∧ ∀ i, ∀ x ∈ S.upper, ‖S.term k g i x‖ ≤ b i := by
  obtain ⟨M,hM⟩ := compact_bound S.lower_closed hc hg
  refine ⟨_,(((weight_norm_summable k).mul_right M).mul_right ‖S.tangent‖).add
    (((weight_norm_summable (k+1)).mul_right M).mul_right ‖S.normal‖),fun i x hx => ?_⟩
  have hb (n) (A : E →L[ℝ] E) : ‖(weight n i • g (S.reflect i x)).comp A‖ ≤
      ‖weight n i‖ * M * ‖A‖ := by
    apply (ContinuousLinearMap.opNorm_comp_le _ _).trans
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hM _ (S.reflect_maps i hx)) (norm_nonneg _)) (norm_nonneg _)
  exact (norm_add_le _ _).trans (add_le_add (hb k _) (hb (k+1) _))

variable [CompleteSpace F]

theorem term_sum (hc : HasCompactSupport g) (hg : ContinuousOn g S.lower)
    {x : E} (hx : x ∈ S.upper) :
    ∑' i, S.term k g i x =
      (S.series k g x).comp S.tangent + (S.series (k+1) g x).comp S.normal := by
  let A : (E →L[ℝ] F) →L[ℝ] E →L[ℝ] F := (ContinuousLinearMap.compL ℝ E E F).flip S.tangent
  let B : (E →L[ℝ] F) →L[ℝ] E →L[ℝ] F := (ContinuousLinearMap.compL ℝ E E F).flip S.normal
  have ha := S.series_summable k hc hg hx
  have hb := S.series_summable (k+1) hc hg hx
  change _ = A (S.series k g x) + B (S.series (k+1) g x)
  rw [series,series,A.map_tsum ha,B.map_tsum hb,← (ha.mapL A).tsum_add (hb.mapL B)]
  rfl

theorem series_deriv (hf : HasCompactSupport f) (hc : HasCompactSupport g)
    (hg : ContinuousOn g S.lower) (hd : ∀ y ∈ S.lower, HasFDerivWithinAt f (g y) S.lower y)
    {x : E} (hx : x ∈ interior S.upper) :
    HasFDerivAt (S.series k f)
      ((S.series k g x).comp S.tangent + (S.series (k+1) g x).comp S.normal) x := by
  obtain ⟨b,hb,hb'⟩ := S.term_bound k hc hg
  have hF : ContinuousOn f S.lower := fun y hy => (hd y hy).continuousWithinAt
  rw [← S.term_sum k hc hg (interior_subset hx)]
  exact hasFDerivAt_tsum_of_isPreconnected hb isOpen_interior S.upper_convex.interior.isPreconnected
    (fun i _ hy => S.term_deriv k hd i hy) (fun i y hy => hb' i y (interior_subset hy))
    hx (S.series_summable k hf hF (interior_subset hx)) hx

theorem series_deriv_closed (hf : HasCompactSupport f) (hc : HasCompactSupport g)
    (hg : ContinuousOn g S.lower) (hd : ∀ y ∈ S.lower, HasFDerivWithinAt f (g y) S.lower y)
    {x : E} (hx : x ∈ S.upper) :
    HasFDerivWithinAt (S.series k f)
      ((S.series k g x).comp S.tangent + (S.series (k+1) g x).comp S.normal) S.upper x := by
  have hF : ContinuousOn f S.lower := fun y hy => (hd y hy).continuousWithinAt
  have h := fun y hy => S.series_deriv k hf hc hg hd (x := y) hy
  have he := (((S.series_continuous k hc hg).clm_comp (continuousOn_const (c := S.tangent))).add
    ((S.series_continuous (k+1) hc hg).clm_comp (continuousOn_const (c := S.normal)))) x hx
  conv => arg 3;rw [← S.upper_dense]
  refine hasFDerivWithinAt_closure_of_tendsto_fderiv
    (fun y hy => (h y hy).differentiableAt.differentiableWithinAt)
    S.upper_convex.interior isOpen_interior ?_ ?_
  · rw [S.upper_dense]
    exact fun y hy => ((S.series_continuous k hf hF) y hy).mono interior_subset
  · exact (he.mono interior_subset).tendsto.congr'
      (eventually_of_mem self_mem_nhdsWithin fun y hy => (h y hy).fderiv.symm)

end NavierStokes.Whitney.Side
