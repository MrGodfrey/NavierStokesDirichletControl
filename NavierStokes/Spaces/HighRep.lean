module

public import NavierStokes.Spaces.HighApprox

/-!
# Continuous representatives on the closed domain

At each point use the limit relative to interior volume, so that
independent one-sided kernels give the same values on overlaps.
-/

@[expose] public section

open Set Filter MeasureTheory Function
open scoped ContDiff ENNReal Topology

noncomputable section

namespace NavierStokes.Domain

variable {d : ℕ} {D : Domain d} {V : Set (Point d)}
  {g : List (Fin d) → D.Bulk ℝ}

/-- Representative selected by the interior essential limit. Only its
restriction to the closure is used. -/
def highRep (D : Domain d) (u : D.Bulk ℝ) (x : Point d) : ℝ :=
  limUnder (𝓝 x ⊓ ae D.bulk) u

theorem highRep_eq {u : D.Bulk ℝ} {f : Point d → ℝ}
    (ho : IsOpen V) (hf : ContinuousOn f (closure D.carrier ∩ V))
    (ha : ∀ᵐ x ∂D.bulk, x ∈ V → f x = u x) : EqOn (D.highRep u) f (closure D.carrier ∩ V) := by
  intro x hx
  have : NeBot (𝓝 x ⊓ ae D.bulk) := by
    rw [inf_neBot_iff_frequently_left]
    intro p hp
    obtain ⟨W,hW,hO,hxW⟩ := mem_nhds_iff.mp (show {y | p y} ∈ 𝓝 x from hp)
    obtain ⟨y,hy⟩ := mem_closure_iff.mp hx.1 _ hO hxW
    refine ((frequently_ae_mem_iff (s := W) (μ := D.bulk)).mpr ?_).mono fun z hz => hW hz
    rw [bulk,Measure.restrict_apply hO.measurableSet]
    exact (volume.measure_pos_of_mem_nhds ((hO.inter D.isOpen).mem_nhds hy)).ne'
  have hV : ∀ᶠ y in 𝓝 x ⊓ ae D.bulk, y ∈ V := (eventually_mem_set.mpr
    (ho.mem_nhds hx.2)).filter_mono inf_le_left
  have hD : ∀ᶠ y in 𝓝 x ⊓ ae D.bulk, y ∈ D.carrier :=
    (ae_restrict_mem D.isOpen.measurableSet).filter_mono inf_le_right
  apply Tendsto.limUnder_eq
  have ht : Tendsto f (𝓝 x ⊓ ae D.bulk) (𝓝 (f x)) := by
    refine (hf x hx).tendsto.mono_left (le_inf inf_le_left (le_principal_iff.mpr ?_))
    exact (hD.and hV).mono fun y hy => ⟨subset_closure hy.1,hy.2⟩
  exact ht.congr' ((hV.and (ha.filter_mono inf_le_right)).mono fun y hy => hy.2 hy.1)

theorem high_patch [NeZero d] {x : Point d} (hx : x ∈ closure D.carrier) :
    ∃ (V : Set (Point d)) (χ : Cutoff d), IsOpen V ∧ x ∈ V ∧
      ∀ g : List (Fin d) → D.Bulk ℝ, D.GradTower g →
      ∃ (A : ℕ → List (Fin d) → Point d → ℝ), (∀ n, D.SmoothTower V (A n)) ∧
      ∀ l, TendstoUniformlyOn (fun n => A n l) (D.highRep (g l)) atTop (closure D.carrier ∩ V) ∧
        (∀ᵐ y ∂D.bulk, y ∈ V → D.highRep (g l) y = g l y) ∧
        ∀ y ∈ closure D.carrier ∩ V, ‖D.highRep (g l) y‖ ≤ HighGrid.control D d χ l g := by
  obtain ⟨V,χ,ho,hxV,h⟩ := high_local_approx hx
  refine ⟨V,χ,ho,hxV,?_⟩
  intro g hg
  obtain ⟨A,f,hA,hf⟩ := h g hg
  refine ⟨A,hA,?_⟩
  intro l
  obtain ⟨hu,ha,hb⟩ := hf l
  have he := highRep_eq ho (hu.continuousOn (Frequently.of_forall
    fun n => (hA n).smooth l |>.continuous.continuousOn)) ha
  refine ⟨hu.congr_right he.symm,?_,fun y hy => by rw [he hy]; exact hb y hy⟩
  filter_upwards [ha,ae_restrict_mem D.isOpen.measurableSet] with y hy hyD
  exact fun hyV => (he ⟨subset_closure hyD,hyV⟩).trans (hy hyV)

theorem GradTower.highRep_continuousOn [NeZero d] (hg : D.GradTower g)
    (l : List (Fin d)) : ContinuousOn (D.highRep (g l)) (closure D.carrier) := by
  intro x hx
  obtain ⟨V,_,ho,hxV,h⟩ := high_patch hx
  obtain ⟨A,hA,hf⟩ := h g hg
  have hc := (hf l).1.continuousOn (Frequently.of_forall
    fun n => (hA n).smooth l |>.continuous.continuousOn)
  exact (hc x ⟨hx,hxV⟩).mono_of_mem_nhdsWithin
    (inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hxV)))

theorem high_bound [NeZero d] (D : Domain d) :
    ∃ s : Finset (Cutoff d), ∀ g : List (Fin d) → D.Bulk ℝ, D.GradTower g →
      ∀ l, D.highRep (g l) =ᵐ[D.bulk] g l ∧
        ∀ y ∈ closure D.carrier, ‖D.highRep (g l) y‖ ≤
          ∑ χ ∈ s, HighGrid.control D d χ l g := by
  classical
  choose V χ ho hx h using fun x : closure D.carrier => high_patch x.property
  obtain ⟨s,hs⟩ := D.compact_closure.elim_finite_subcover V ho
    (fun y hy => mem_iUnion.mpr ⟨⟨y,hy⟩,hx _⟩)
  refine ⟨s.image χ,?_⟩
  intro g hg l
  choose A hA hf using fun x => h x g hg
  constructor
  · filter_upwards [ae_restrict_mem D.isOpen.measurableSet,
      (eventually_all_finset s).mpr (fun x _ => (hf x l).2.1)] with y hy he
    obtain ⟨x,hxs,hyV⟩ := mem_iUnion₂.mp (hs (subset_closure hy))
    exact he x hxs hyV
  · intro y hy
    obtain ⟨x,hxs,hyV⟩ := mem_iUnion₂.mp (hs hy)
    exact ((hf x l).2.2 y ⟨hy,hyV⟩).trans
      (Finset.single_le_sum (fun φ _ => HighGrid.control_nonneg d φ l g)
        (Finset.mem_image_of_mem χ hxs))

theorem GradTower.highRep_ae [NeZero d] (hg : D.GradTower g)
    (l : List (Fin d)) : D.highRep (g l) =ᵐ[D.bulk] g l :=
  ((D.high_bound.choose_spec g hg) l).1

end NavierStokes.Domain
