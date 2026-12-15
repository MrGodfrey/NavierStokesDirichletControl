module

public import NavierStokes.Potential.WallBounds

/-!
# Uniform first order expansion up to the wall

A chart permits a mean value estimate on a convex set. Subtract the
linear part before changing coordinates, so the derivative at the centre
vanishes regardless of the chart.
-/

@[expose] public section

open Set Filter Topology Metric
open scoped ContDiff NNReal

noncomputable section

namespace NavierStokes.Domain

variable {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]

private theorem small_patch {S T : Set E} {F : E → V} {q : E → E} {z : E}
    (hs : UniqueDiffOn ℝ S) (hf : ContDiffOn ℝ ∞ F S)
    (ht : Convex ℝ T) (hz : z ∈ T) (hm : MapsTo q T S)
    (hq : ∀ w ∈ T, ContDiffAt ℝ 1 q w) (h0 : fderivWithin ℝ F S (q z) = 0)
    {K : ℝ≥0} (hk : 0 < K) :
    ∃ R ∈ 𝓝[T] z, LipschitzOnWith K (F ∘ q) R := by
  let A := fun y => (fderivWithin ℝ F S (q y)).comp (fderiv ℝ q y)
  have hA : ContinuousWithinAt A T z :=
    (((hf.fderivWithin hs (by simp : ∞ + 1 ≤ ∞)).continuousOn (q z) (hm hz)).comp
      (hq z hz).continuousAt.continuousWithinAt hm).clm_comp
      ((hq z hz).continuousAt_fderiv one_ne_zero).continuousWithinAt
  apply ht.exists_nhdsWithin_lipschitzOnWith_of_hasFDerivWithinAt_of_nnNorm_lt _ hA K
  · simpa [A,h0]
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact ((hf.differentiableOn (by simp) _ (hm hy)).hasFDerivWithinAt.comp y
    ((hq _ hy).differentiableAt one_ne_zero).hasFDerivAt.hasFDerivWithinAt hm)

variable {d : ℕ} {D : Domain d}

def closedTube (D : Domain d) (E : Type) : Set (E × Point d) := univ ×ˢ closure D.carrier

theorem uniqueDiffOn_closedTube (D : Domain d) :
    UniqueDiffOn ℝ (D.closedTube E) := uniqueDiffOn_univ.prod D.uniqueDiffOn_closure

theorem closedTube_small {F : E × Point d → V} (hf : ContDiffOn ℝ ∞ F (D.closedTube E))
    {z : E × Point d} (hz : z ∈ D.closedTube E)
    (h0 : fderivWithin ℝ F (D.closedTube E) z = 0) {K : ℝ≥0} (hk : 0 < K) :
    ∃ R ∈ 𝓝[D.closedTube E] z, LipschitzOnWith K F R := by
  let S := D.closedTube E
  by_cases hi : z.2 ∈ D.carrier
  · have h : S ∈ 𝓝 z := prod_mem_nhds univ_mem
      (mem_of_superset (D.isOpen.mem_nhds hi) subset_closure)
    rw [fderivWithin_of_mem_nhds h] at h0
    obtain ⟨t,ht,hl⟩ := ((hf.of_le (show 1 ≤ ∞ by simp)).contDiffAt h
      ).exists_lipschitzOnWith_of_nnNorm_lt K (by simpa [h0])
    exact ⟨t,mem_nhdsWithin_of_mem_nhds ht,hl⟩
  obtain ⟨C⟩ := flatChart_exists (D := D) (x := z.2)
    ⟨hz.2,by rwa [D.isOpen.interior_eq]⟩
  obtain ⟨W,_,hc,hw,ht,hm,hpre⟩ := C.interior_patch hz.2
  let T : Set (E × Point d) := univ ×ˢ closure W
  let p := fun y : E × Point d => (y.1,C.e y.2)
  let q := fun y : E × Point d => (y.1,C.e.symm y.2)
  have hp : ContDiffAt ℝ 1 p z :=
    contDiffAt_fst.prodMk (((C.smooth.of_le (show 1 ≤ ∞ by simp)).contDiffAt
      (C.e.open_source.mem_nhds C.center)).comp z contDiffAt_snd)
  have hu : ContDiffOn ℝ 1 C.e.symm (closure W) :=
    (C.smooth_inv.of_le (by simp)).mono ht
  have hq : ∀ w ∈ T, ContDiffAt ℝ 1 q w := fun w hw' =>
    contDiffAt_fst.prodMk (((C.smooth_inv.of_le (show 1 ≤ ∞ by simp)).contDiffAt
      (C.e.open_target.mem_nhds (ht hw'.2))).comp _ contDiffAt_snd)
  have hmap : MapsTo q T S := fun _ hy =>
    ⟨mem_univ _,hm.closure_of_continuousOn hu.continuousOn hy.2⟩
  have hconv : Convex ℝ T := convex_univ.prod hc.closure
  have hT : p z ∈ T := ⟨mem_univ _,hw⟩
  obtain ⟨L,s,h₃,h₄⟩ := hp.exists_lipschitzOnWith
  have hsmall : 0 < K / (L+1) := by positivity
  obtain ⟨t,h₁,h₂⟩ := small_patch D.uniqueDiffOn_closedTube hf hconv hT hmap hq
    (by simpa [p,q,C.e.left_inv C.center]) hsmall
  have hproj : Tendsto Prod.snd (𝓝[S] z) (𝓝[closure D.carrier] z.2) :=
    continuousWithinAt_snd.tendsto_nhdsWithin (fun _ hy => hy.2)
  have hpT : Tendsto p (𝓝[S] z) (𝓝[T] (p z)) := by
    refine le_inf hp.continuousAt.continuousWithinAt.tendsto (le_principal_iff.mpr ?_)
    have hmem : Prod.snd ⁻¹' (C.e ⁻¹' closure W) ∈ 𝓝[S] z := hproj hpre
    change p ⁻¹' T ∈ 𝓝[S] z
    exact mem_of_superset hmem fun _ hy => ⟨mem_univ _,hy⟩
  let R := s ∩ (p ⁻¹' t) ∩ (Prod.snd ⁻¹' C.e.source)
  have hR : R ∈ 𝓝[S] z := inter_mem
    (inter_mem (mem_nhdsWithin_of_mem_nhds h₃) (hpT h₁))
    (continuousWithinAt_snd.preimage_mem_nhdsWithin (C.e.open_source.mem_nhds C.center))
  have he (y) (hy : y ∈ R) : (F ∘ q ∘ p) y = F y := by
    simp [p,q,C.e.left_inv hy.2]
  have hL := h₂.comp (h₄.mono (show R ⊆ s from fun _ hy => hy.1.1))
    (show MapsTo p R t from fun _ hy => hy.1.2)
  refine ⟨R,hR,?_⟩
  have hle : K / (L+1) * L ≤ K := by
    exact (mul_le_mul_of_nonneg_left (show L ≤ L+1 by simp) hsmall.le).trans_eq
      (div_mul_cancel₀ _ (by positivity))
  intro y hy w hw'
  rw [← he y hy,← he w hw']
  exact (hL.weaken hle) hy hw'

theorem closedTube_taylor {F : E × Point d → V} (hf : ContDiffOn ℝ ∞ F (D.closedTube E))
    {z : E × Point d} (hz : z ∈ D.closedTube E) {ε : ℝ} (hε : 0 < ε) :
    ∃ U : Set (E × Point d), IsOpen U ∧ z ∈ U ∧
      ∀ x ∈ U ∩ D.closedTube E, ∀ y ∈ U ∩ D.closedTube E,
        ‖F y - F x - fderivWithin ℝ F (D.closedTube E) x (y - x)‖ ≤ ε * ‖y - x‖ := by
  let A := fderivWithin ℝ F (D.closedTube E)
  let G := fun x => F x - A z x
  have hg : ContDiffOn ℝ ∞ G (D.closedTube E) := hf.sub (A z).contDiff.contDiffOn
  have h₀ : fderivWithin ℝ G (D.closedTube E) z = 0 := by
    have h := (hf.differentiableOn (by simp) z hz).hasFDerivWithinAt.sub
      (A z).hasFDerivAt.hasFDerivWithinAt
    exact (h.fderivWithin (D.uniqueDiffOn_closedTube _ hz)).trans (sub_self _)
  let K : ℝ≥0 := ⟨ε/2,(half_pos hε).le⟩
  obtain ⟨R,hR,hgR⟩ := closedTube_small hg hz h₀ (K := K) (half_pos hε)
  have hc := (hf.fderivWithin D.uniqueDiffOn_closedTube (by simp : ∞ + 1 ≤ ∞)).continuousOn z hz
  obtain ⟨U,hU,ho,hu⟩ := mem_nhdsWithin.mp
    (inter_mem hR (hc (ball_mem_nhds (A z) (half_pos hε))))
  refine ⟨U,hU,ho,fun x hx y hy => ?_⟩
  have h₁ := hgR.dist_le_mul y (hu hy).1 x (hu hx).1
  rw [dist_eq_norm,dist_eq_norm] at h₁
  have h₂ : ‖A z - A x‖ ≤ ε/2 := by
    rw [← dist_eq_norm,dist_comm]
    exact (show dist (A x) (A z) < ε/2 from (hu hx).2).le
  have he : F y - F x - A x (y-x) = G y - G x + (A z - A x) (y-x) := by
    simp only [G,sub_apply,map_sub]
    abel
  rw [he]
  refine (norm_add_le _ _).trans ((add_le_add h₁ (((A z - A x).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right h₂ (norm_nonneg _)))).trans ?_)
  change ε/2 * _ + ε/2 * _ ≤ _
  linarith

theorem closedTube_uniform {F : E × Point d → V} (hf : ContDiffOn ℝ ∞ F (D.closedTube E))
    {K : Set (E × Point d)} (hK : IsCompact K) (hs : K ⊆ D.closedTube E) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ x ∈ K, ∀ y ∈ D.closedTube E, dist y x < δ →
        ‖F y - F x - fderivWithin ℝ F (D.closedTube E) x (y - x)‖ ≤ ε * ‖y - x‖ := by
  choose U ho hu he using fun z : K => closedTube_taylor hf (hs z.property) hε
  obtain ⟨δ,hδ,hd⟩ := lebesgue_number_lemma_of_metric hK ho
    (fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,hu _⟩)
  refine ⟨δ,hδ,fun x hx y hy h => ?_⟩
  obtain ⟨z,hz⟩ := hd x hx
  exact he z x ⟨hz (mem_ball_self hδ),hs hx⟩ y ⟨hz h,hy⟩

end NavierStokes.Domain
