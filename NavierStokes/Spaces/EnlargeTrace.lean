module

public import NavierStokes.Spaces.EnlargeJet
public import NavierStokes.Spaces.HDensity

/-! # Traces supported on the opened wall and transfer of H¹ estimates -/

@[expose] public section

open Set Filter MeasureTheory
open scoped ContDiff Topology

noncomputable section

namespace NavierStokes.Domain.Enlargement

variable {d : ℕ} {D : Domain d} {Γ : Set (Point d)} (h : D.Enlargement Γ)
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

theorem extend_smallH1_iff {u : D.Bulk E} (hu : D.H10 u) (η : ℝ) :
    h.G.SmallH1 (h.extend u) η ↔ D.SmallH1 u η := by
  obtain ⟨g,hg,hz⟩ := hu
  let z : D.Jet E := WithLp.toLp 2 (u,g)
  have he : h.G.SmallH1 (h.extendJet z).fst η ↔ ‖h.extendJet z‖ < η :=
    smallH1_iff (h.extend_closure_grad hz) η
  rw [h.extendJet_fst,LinearIsometry.norm_map] at he
  exact he.trans (smallH1_iff hg η).symm

variable [NeZero d]

theorem restrict_smallH1 {u : h.G.Bulk E} {η : ℝ} (hu : h.G.SmallH1 u η) :
    D.SmallH1 (h.restrict u) η := by
  obtain ⟨g,hg,hz⟩ := hu
  let z : h.G.Jet E := WithLp.toLp 2 (u,g)
  have he : D.SmallH1 (h.restrictJet z).fst η ↔ ‖h.restrictJet z‖ < η :=
    smallH1_iff (h.restrict_grad (z := z) hg) η
  rw [h.restrictJet_fst] at he
  exact he.mpr ((h.restrictJet_norm z).trans_lt hz)

theorem restrict_trace (z : h.G.gradientGraph E)
    (hz : z.val ∈ closure (h.G.compactJets E)) :
    D.OffPatchZero h.patch (D.traceMap E (h.restrictH1 z)) := by
  obtain ⟨w,hw,ht⟩ := mem_closure_iff_seq_limit.mp hz
  choose f hf _ hc using (show ∀ n, ∃ f : Point d → E, h.G.Represents (w n) f ∧
    HasCompactSupport f ∧ tsupport f ⊆ h.G.carrier from hw)
  let v : ℕ → h.G.gradientGraph E := fun n => ⟨w n,(hf n).hasGrad⟩
  have hv : Tendsto v atTop (𝓝 z) := tendsto_subtype_rng.mpr ht
  apply (D.offPatchZero_isClosed h.patch (E := E)).mem_of_tendsto
    (((D.traceMap E).continuous.tendsto _).comp
      ((h.restrictH1.continuous.tendsto z).comp hv))
  refine Eventually.of_forall fun n => ?_
  change D.OffPatchZero h.patch (D.traceMap E (h.restrictH1 (v n)))
  have he := traceMap_of_represents (z := h.restrictH1 (v n)) (h.restrict_represents (hf n))
  filter_upwards [D.ae_boundary,he] with x hx hfx
  intro ho
  rw [hfx]
  exact image_eq_zero_of_notMem_tsupport fun h => ho ⟨hx,hc n h⟩

theorem restrict_H10 {u : h.G.Bulk E} (hu : h.G.H10 u) :
    ∃ a, D.HasTrace (h.restrict u) a ∧ D.OffPatchZero h.patch a := by
  obtain ⟨g,hg,hz⟩ := hu
  let z : h.G.gradientGraph E := ⟨WithLp.toLp 2 (u,g),hg⟩
  exact ⟨_,hasTrace_traceMap (h.restrictH1 z),h.restrict_trace z hz⟩

theorem restrict_V {u : h.G.Velocity} (hu : u ∈ h.G.V) :
    h.restrict u ∈ D.VGamma h.patch :=
  ⟨h.restrict_divFree (h.G.divFree_of_mem_H hu.1),h.restrict_H10 hu.2⟩

theorem restrict_VGamma {u : h.G.Velocity} (hu : u ∈ h.G.V) :
    h.restrict u ∈ D.VGamma Γ := by
  obtain ⟨hd,a,ha,ho⟩ := h.restrict_V hu
  refine ⟨hd,a,ha,?_⟩
  filter_upwards [ho] with x hx
  exact fun hn => hx fun hm => hn (h.patch_sub (subset_closure hm))

theorem restrict_H {u : h.G.Velocity} (hu : u ∈ h.G.H)
    : h.restrict u ∈ D.L2Gamma h.patch := by
  refine closure_mono ?_ (mem_closure_image h.restrict.continuous.continuousAt (h.G.H_subset_closure_V hu))
  rintro _ ⟨w,hw,rfl⟩
  exact h.restrict_V hw

theorem restrict_HGamma {u : h.G.Velocity} (hu : u ∈ h.G.H) :
    h.restrict u ∈ D.L2Gamma Γ := by
  refine closure_mono ?_ (mem_closure_image h.restrict.continuous.continuousAt
    (h.G.H_subset_closure_V hu))
  rintro _ ⟨w,hw,rfl⟩
  exact h.restrict_VGamma hw

end NavierStokes.Domain.Enlargement
