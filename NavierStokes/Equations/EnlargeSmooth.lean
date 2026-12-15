module

public import NavierStokes.Spaces.EnlargeSobolev
public import NavierStokes.Spaces.Whitney
public import NavierStokes.Equations.EnlargeWeak
public import NavierStokes.Stokes.NormalPath

/-! # Smooth restrictions and wall support of a time cut-off -/

@[expose] public section

open Set Filter MeasureTheory
open scoped ContDiff

noncomputable section

namespace NavierStokes.Domain.Enlargement

open Strong

variable {d : ℕ} {D : Domain d} {Γ : Set (Point d)} (h : D.Enlargement Γ)
variable {a b : ℝ} {u : h.G.Path} {I : Set ℝ} {t : ℝ}

theorem restrict_order {k : ℕ} (hu : SmoothOrder h.G k u I) :
    SmoothOrder D k (h.restrict ∘ u) I := by
  obtain ⟨U,hU,he⟩ := hu
  refine ⟨h.restrictVector k ∘ U,(h.restrictVector k).contDiff.comp_contDiffOn hU,?_⟩
  intro t ht
  rw [Function.comp_apply,h.restrictVector_apply,he t ht]
  rfl

variable [NeZero d]

theorem restrict_highRep {w : h.G.Bulk ℝ} (hw : h.G.HasAllGrad w) :
    EqOn (D.highRep (h.restrict w)) (h.G.highRep w) (closure D.carrier) := by
  refine (highRep_eq (V := univ) (u := h.restrict w) (f := h.G.highRep w) isOpen_univ
    (hw.highRep_smoothOn.1.continuousOn.mono (inter_subset_left.trans (closure_mono h.sub)))
    ?_).mono (subset_inter (Subset.refl _) (subset_univ _))
  filter_upwards [hw.highRep_smoothOn.2.filter_mono (ae_mono h.bulk_le),
    h.restrict_ae w] with x hx he
  exact fun _ => hx.trans he.symm

theorem restrict_field (hu : ∀ k, SmoothOrder h.G k u I) :
    EqOn (field (h.restrict ∘ u)) (field u) (I ×ˢ closure D.carrier) := by
  intro p hp
  apply PiLp.ext
  intro i
  rw [field_apply,field_apply,Function.comp_apply,h.restrict_component]
  exact h.restrict_highRep (component_all hu hp.1 i) hp.2

theorem restricted_field_zero (hu : ∀ k, SmoothOrder h.G k u I) (ht : t ∈ I)
    (hv : u t ∈ h.G.V) {x : Point d} (hx : x ∈ frontier D.carrier) (ho : x ∉ h.patch) :
    field (h.restrict ∘ u) (t,x) = 0 :=
  (h.restrict_field hu ⟨ht,frontier_subset_closure hx⟩).trans
    (field_boundary_zero hu ht hv (h.common_wall hx ho))

/-- A time cut-off supported on the regular interval gives an ambient smooth
lifting on the old cylinder, supported on the opened piece of its wall.
Nothing is asserted about the values of this lifting outside the cylinder. -/
theorem cutoff_lifting (hu : ∀ k, SmoothOrder h.G k u (Icc a b))
    (hj : ContDiffOn ℝ ∞ (field u) (Icc a b ×ˢ closure h.G.carrier))
    (hv : ∀ t ∈ Icc a b, u t ∈ h.G.V)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (ht : tsupport χ ⊆ Icc a b) :
    ∃ F : SpaceTime d → Point d, ContDiff ℝ ∞ F ∧ HasCompactSupport F ∧
      (∀ t, (fun x => F (t,x)) =ᵐ[D.bulk] ⇑(χ t • h.restrict (u t))) ∧
      (∀ p ∈ Icc a b ×ˢ closure D.carrier, F p = χ p.1 • field u p) ∧
      ∀ i, D.wallSupport (fun p => F p i) ⊆ tsupport χ ×ˢ closure h.patch := by
  obtain ⟨f,hf,hc,he⟩ := D.extend_cylinder (hj.mono
    (prod_mono Subset.rfl (closure_mono h.sub)))
  let F := fun p : SpaceTime d => χ p.1 • f p
  have hF (p : SpaceTime d) (hp : p ∈ Icc a b ×ˢ closure D.carrier) :
      F p = χ p.1 • field u p := congrArg (χ p.1 • ·) (he hp).symm
  have hco : HasCompactSupport F := hc.smul_left (f := fun p : SpaceTime d => χ p.1)
  have hsm : ContDiff ℝ ∞ F := (hχ.comp contDiff_fst).smul hf
  refine ⟨F,hsm,hco,?_,hF,?_⟩
  · intro t
    by_cases hm : t ∈ Icc a b
    · refine EventuallyEq.trans ?_ (Lp.coeFn_smul (χ t) (h.restrict (u t))).symm
      filter_upwards [ae_restrict_mem D.isOpen.measurableSet,
        (field_ae hu hm).filter_mono (ae_mono h.bulk_le),h.restrict_ae (u t)] with x hx ha hb
      rw [hF (t,x) ⟨hm,subset_closure hx⟩,ha,Pi.smul_apply,hb]
    have hz : χ t = 0 := image_eq_zero_of_notMem_tsupport fun hs => hm (ht hs)
    simp only [F,hz,zero_smul]
    exact (Lp.coeFn_zero _ _ _).symm
  intro i
  refine closure_minimal ?_ ((isClosed_tsupport χ).prod (isClosed_closure (s := h.patch)))
  intro p hp
  have hn : χ p.1 ≠ 0 := by
    intro hz
    apply hp.2
    simp [F,hz]
  have hs : p.1 ∈ tsupport χ := subset_tsupport χ hn
  refine ⟨hs,subset_closure ?_⟩
  by_contra ho
  have hz := field_boundary_zero hu (ht hs) (hv _ (ht hs)) (h.common_wall hp.1 ho)
  apply hp.2
  change F p i = 0
  change field u p = 0 at hz
  rw [hF p ⟨ht hs,frontier_subset_closure hp.1⟩,hz,smul_zero]
  rfl

end NavierStokes.Domain.Enlargement
