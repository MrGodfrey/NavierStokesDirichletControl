module

public import NavierStokes.Potential.WallFlow

/-!
# Lipschitz bounds on closed spacetime cylinders

A wall chart sends a relative neighborhood of a wall point into the
closure of a convex patch. Apply the local mean-value estimate there
and pull the Lipschitz estimate back to the physical coordinates.
-/

@[expose] public section

open Set Filter Topology
open scoped ContDiff NNReal

noncomputable section

namespace NavierStokes.Domain

variable {d : ℕ} {D : Domain d}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem locallyLipschitzOn_cylinder {F : (ℝ × Point d) → E}
    (hf : ContDiffOn ℝ 1 F (univ ×ˢ closure D.carrier)) :
    LocallyLipschitzOn (univ ×ˢ closure D.carrier) F := by
  intro z hz
  let S : Set (ℝ × Point d) := univ ×ˢ closure D.carrier
  by_cases hi : z.2 ∈ D.carrier
  · have h : S ∈ 𝓝 z := prod_mem_nhds univ_mem
      (mem_of_superset (D.isOpen.mem_nhds hi) subset_closure)
    obtain ⟨K,t,ht,hl⟩ := (hf.contDiffAt h).exists_lipschitzOnWith
    exact ⟨K,t,mem_nhdsWithin_of_mem_nhds ht,hl⟩
  obtain ⟨C⟩ := flatChart_exists (D := D) (x := z.2)
    ⟨hz.2,by rwa [D.isOpen.interior_eq]⟩
  obtain ⟨W,_,hc,hw,ht,hm,hpre⟩ := C.interior_patch hz.2
  let T : Set (ℝ × Point d) := univ ×ˢ closure W
  let p := fun y : ℝ × Point d => (y.1,C.e y.2)
  let q := fun y : ℝ × Point d => (y.1,C.e.symm y.2)
  have hp : ContDiffAt ℝ 1 p z :=
    contDiffAt_fst.prodMk (((C.smooth.of_le (show 1 ≤ ∞ by simp)).contDiffAt
      (C.e.open_source.mem_nhds C.center)).comp z contDiffAt_snd)
  have hu : ContDiffOn ℝ 1 C.e.symm (closure W) :=
    (C.smooth_inv.of_le (by simp)).mono ht
  have hq : ContDiffOn ℝ 1 q T :=
    contDiffOn_fst.prodMk (hu.comp contDiffOn_snd fun _ hy => hy.2)
  have hmap : MapsTo q T S := fun _ hy =>
    ⟨mem_univ _,hm.closure_of_continuousOn hu.continuousOn hy.2⟩
  have hconv : Convex ℝ T := convex_univ.prod hc.closure
  have hT : p z ∈ T := ⟨mem_univ _,hw⟩
  obtain ⟨K,t,h₁,h₂⟩ := ((hf.comp hq hmap) _ hT).exists_lipschitzOnWith hconv
  obtain ⟨L,s,h₃,h₄⟩ := hp.exists_lipschitzOnWith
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
  refine ⟨K*L,R,hR,?_⟩
  intro y hy w hw
  rw [← he y hy,← he w hw]
  exact hL hy hw

theorem IsWallField.bounds {U : ℝ → Point d → Point d} (h : D.IsWallField U) (a b : ℝ) :
    ∃ K : ℝ≥0, ∀ t ∈ Icc a b, LipschitzOnWith K (U t) (closure D.carrier) ∧
      ∀ x ∈ closure D.carrier, ‖U t x‖ ≤ (K : ℝ) := by
  have hs : Icc a b ×ˢ closure D.carrier ⊆ (univ : Set ℝ) ×ˢ closure D.carrier :=
    prod_mono (subset_univ _) (Subset.refl _)
  have hc := (isCompact_Icc (a := a) (b := b)).prod D.compact_closure
  obtain ⟨K,hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hc
    ((locallyLipschitzOn_cylinder (h.smooth.of_le (by simp))).mono hs)
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuousOn (h.smooth.continuousOn.mono hs)
  refine ⟨max K C.toNNReal,?_⟩
  intro t ht
  constructor
  · apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    have he := (hK.weaken (le_max_left K C.toNNReal)).dist_le_mul
      (x := (t,x)) (y := (t,y)) ⟨ht,hx⟩ ⟨ht,hy⟩
    simpa [Prod.dist_eq] using he
  · intro x hx
    exact (hC (t,x) ⟨ht,hx⟩).trans (Real.le_coe_toNNReal _ |>.trans
      (NNReal.coe_le_coe.mpr (le_max_right _ _)))

end NavierStokes.Domain
