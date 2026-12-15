module

public import NavierStokes.Spaces.WhitneyHalf
public import NavierStokes.Spaces.Partition

/-! # Localization, change of coordinates and assembly on a compact set -/

@[expose] public section

open Set Filter
open scoped ContDiff Topology

noncomputable section

namespace NavierStokes.Whitney

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {s t u U : Set E} {x : E} {f : E → F}

/-- A local smooth continuation of f from s to t near x. -/
def Local (s t : Set E) (f : E → F) (x : E) : Prop :=
  ∃ (V : Set E) (g : E → F), IsOpen V ∧ x ∈ V ∧
    ContDiffOn ℝ ∞ g (t ∩ V) ∧ EqOn f g (s ∩ V)

theorem cutoff_contDiff (ho : IsOpen U) (hf : ContDiffOn ℝ ∞ f (s ∩ U))
    {χ : E → ℝ} (hc : ContDiff ℝ ∞ χ) (hs : tsupport χ ⊆ U) :
    ContDiffOn ℝ ∞ (χ • f) s := by
  intro y hy
  by_cases h : y ∈ tsupport χ
  · exact hc.contDiffWithinAt.smul
      ((hf y ⟨hy,hs h⟩).mono_of_mem_nhdsWithin (inter_mem self_mem_nhdsWithin
        (mem_nhdsWithin_of_mem_nhds (ho.mem_nhds (hs h)))))
  · apply (contDiffWithinAt_const (c := (0 : F))).congr_of_eventuallyEq_of_mem _ hy
    filter_upwards [mem_nhdsWithin_of_mem_nhds
      (isClosed_closure.isOpen_compl.mem_nhds h)] with z hz
    rw [Pi.smul_apply',image_eq_zero_of_notMem_tsupport hz,zero_smul]

theorem Local.trans (h : Local s t f x) (hs : s ⊆ t)
    (h' : ∀ g : E → F, ∀ V : Set E, IsOpen V → x ∈ V →
      ContDiffOn ℝ ∞ g (t ∩ V) → Local t u g x) : Local s u f x := by
  obtain ⟨V,g,ho,hx,hg,he⟩ := h
  obtain ⟨W,G,ho',hx',hG,he'⟩ := h' g V ho hx hg
  exact ⟨V ∩ W,G,ho.inter ho',⟨hx,hx'⟩,hG.mono (fun _ hz => ⟨hz.1,hz.2.2⟩),
    fun _ hz => (he ⟨hz.1,hz.2.1⟩).trans (he' ⟨hs hz.1,hz.2.2⟩)⟩

variable [FiniteDimensional ℝ E]

theorem assemble (hs : IsCompact s) (h : ∀ x ∈ s, Local s univ f x) :
    ∃ g : E → F, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧ EqOn f g s := by
  classical
  choose V g ho hx hg he using fun x : s => h x x.property
  have hcov : s ⊆ ⋃ i, V i := fun y hy => mem_iUnion.mpr ⟨⟨y,hy⟩,hx _⟩
  obtain ⟨J,χ,W,_,hW,hχ,h1⟩ := finite_smooth_partition V ho hs hcov
  refine ⟨∑ i ∈ J, χ i • g i,?_,?_,?_⟩
  · simpa only [← Finset.sum_apply] using ContDiff.sum (s := J) (f := fun i => χ i • g i) (fun i _ => contDiffOn_univ.mp
      (cutoff_contDiff (ho i) (hg i) (hχ i).1 (hχ i).2.2.1))
  · suffices ∀ K : Finset s, HasCompactSupport (∑ i ∈ K, χ i • g i) from this J
    intro K
    induction K using Finset.induction_on with
    | empty => rw [Finset.sum_empty]; exact .zero
    | @insert i K hi ih =>
      rw [Finset.sum_insert hi]
      exact (HasCompactSupport.smul_right (hχ i).2.1).add ih
  · intro y hy
    rw [Finset.sum_apply]
    calc
      f y = ∑ i ∈ J, χ i y • f y := by rw [← Finset.sum_smul,h1 y (hW hy),one_smul]
      _ = _ := by
        apply Finset.sum_congr rfl
        intro i _
        by_cases hy' : y ∈ tsupport (χ i)
        · exact congrArg (χ i y • ·) (he i ⟨hy,(hχ i).2.2.1 hy'⟩)
        · simp [image_eq_zero_of_notMem_tsupport hy']

variable [CompleteSpace F]

theorem Side.local_extension (S : Side E) (ho : IsOpen U) (hx : x ∈ U)
    (hf : ContDiffOn ℝ ∞ f (S.lower ∩ U)) : Local S.lower S.carrier f x := by
  obtain ⟨χ,V,hχ,hc,hs,_,hV,hxV,h1⟩ := smooth_plateau (isCompact_singleton (x := x))
    ho (singleton_subset_iff.mpr hx)
  have H := S.extension_smooth 0 hc.smul_right (cutoff_contDiff ho hf hχ hs)
  refine ⟨V,_,hV,singleton_subset_iff.mp hxV,H.mono inter_subset_left,fun y hy => ?_⟩
  rw [S.extension_lower 0 _ hy.1,Pi.smul_apply',h1 y hy.2,one_smul]

theorem Side.local_chart (S : Side E) {e r : E → E} {V : Set E}
    (ho : IsOpen U) (hv : IsOpen V) (hx : x ∈ U) (hx' : e x ∈ V)
    (he : ContDiffOn ℝ ∞ e U) (hr : ContDiffOn ℝ ∞ r V)
    (hinv : ∀ y ∈ U, r (e y) = y)
    (hm : MapsTo e (t ∩ U) S.carrier) (hs : MapsTo e (s ∩ U) S.lower)
    (hr' : MapsTo r (S.lower ∩ V) s) (hf : ContDiffOn ℝ ∞ f s) :
    Local s t f x := by
  obtain ⟨W,g,hW,hxW,hg,hg'⟩ := S.local_extension hv hx'
    (hf.comp (hr.mono inter_subset_right) hr')
  have hO : IsOpen (U ∩ e ⁻¹' W) := he.continuousOn.isOpen_inter_preimage ho hW
  refine ⟨_,g ∘ e,hO,⟨hx,hxW⟩,hg.comp (he.mono (fun _ hz => hz.2.1))
    (fun _ hz => ⟨hm ⟨hz.1,hz.2.1⟩,hz.2.2⟩),fun y hy => ?_⟩
  have H := hg' ⟨hs ⟨hy.1,hy.2.1⟩,hy.2.2⟩
  rwa [Function.comp_apply,hinv y hy.2.1] at H

end NavierStokes.Whitney
