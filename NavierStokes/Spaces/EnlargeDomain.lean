module

public import NavierStokes.Spaces.EnlargeMap

/-! # Enlarging the domain through a prescribed open wall patch -/

@[expose] public section

open Set Filter Metric InnerProductSpace
open scoped ContDiff RealInnerProductSpace Topology

noncomputable section

namespace NavierStokes.Domain

variable {d : ℕ} {D : Domain d} {Γ : Set (Point d)}

/-- A smooth extension through an open patch. Outside its compact support
the two domains even agree in a neighborhood of each old wall point. -/
structure Enlargement (D : Domain d) (Γ : Set (Point d)) where
  G : Domain d
  sub : D.carrier ⊆ G.carrier
  across : (frontier D.carrier ∩ G.carrier).Nonempty
  support : closure (frontier D.carrier ∩ G.carrier) ⊆ Γ
  fixed : ∀ x ∈ frontier D.carrier, x ∉ Γ →
    G.carrier =ᶠ[𝓝 x] D.carrier ∧ G.normal x = D.normal x

namespace Enlargement

variable (h : D.Enlargement Γ)

def patch : Set (Point d) := frontier D.carrier ∩ h.G.carrier

theorem patch_open : D.IsPatch h.patch := ⟨h.across,h.G.carrier,h.G.isOpen,rfl⟩

theorem patch_sub : closure h.patch ⊆ Γ := h.support

theorem patch_compact : IsCompact (closure h.patch) :=
  D.compact_boundary.of_isClosed_subset isClosed_closure
    (closure_minimal h.patch_open.subset isClosed_frontier)

theorem common_wall {x : Point d} (hx : x ∈ frontier D.carrier) (ho : x ∉ h.patch) :
    x ∈ frontier h.G.carrier := by
  rw [h.G.isOpen.frontier_eq]
  exact ⟨closure_mono h.sub (frontier_subset_closure hx),fun hi => ho ⟨hx,hi⟩⟩

theorem control : h.G.IsInteriorControl (h.G.carrier \ closure D.carrier) := by
  obtain ⟨x,hx,hi⟩ := h.across
  exact ⟨exterior_near hx (h.G.isOpen.mem_nhds hi),
    h.G.isOpen.sdiff isClosed_closure,sdiff_subset⟩

theorem ball : ∃ (x : Point d) (r : ℝ), 0 < r ∧
    closedBall x r ⊆ h.G.carrier \ closure D.carrier := h.control.exists_ball

end Enlargement

/-- The extension may be centered at any chosen point of the patch. -/
theorem IsPatch.enlarge_at (h : D.IsPatch Γ) {a : Point d} (ha : a ∈ Γ) :
    ∃ e : D.Enlargement Γ, a ∈ e.patch := by
  obtain ⟨_,U,ho,rfl⟩ := h
  obtain ⟨r,hr,hball⟩ := Metric.isOpen_iff.mp ho a ha.2
  let χ : ContDiffBump a := ⟨r/4,r/2,by positivity,by linarith⟩
  have hχ : tsupport (⇑χ) ⊆ U := by
    rw [χ.tsupport_eq]
    exact (closedBall_subset_ball (half_lt_self hr)).trans hball
  obtain ⟨W⟩ := D.inwardFlow_exists
  let V := fun x => χ x • W.W x
  have hv : ContDiff ℝ ∞ V := χ.contDiff.smul W.smooth
  have hc : HasCompactSupport V := χ.hasCompactSupport.smul_right
  obtain ⟨b,hb,hm⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp W.eventually_mapsTo
  obtain ⟨δ,⟨e,he,hs,hi⟩,hδ,hl⟩ := ((small_perturbation hv hc).and
    (show ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ ∧ δ < b from
      Ioo_mem_nhdsGT hb)).exists
  let G := D.pullDomain e hs hi
  have hmem (x : Point d) : x ∈ G.carrier ↔ e x ∈ D.carrier := Iff.rfl
  have heq (x : Point d) : e x = W.phi (δ * χ x) x := by
    rw [he,InwardFlow.phi,mul_smul]
  have hfix (x : Point d) (hx : χ x = 0) : e x = x := by rw [heq,hx,mul_zero,W.phi_zero]
  have hin (x : Point d) (hx : x ∈ closure D.carrier) (hp : χ x ≠ 0) : x ∈ G.carrier := by
    rw [hmem,heq]
    exact hm (show δ * χ x ∈ Ioc 0 b from ⟨mul_pos hδ (lt_of_le_of_ne χ.nonneg (Ne.symm hp)),
      (mul_le_of_le_one_right hδ.le χ.le_one).trans hl.le⟩) hx
  have hsub : D.carrier ⊆ G.carrier := by
    intro x hx
    by_cases hp : χ x = 0
    · rwa [hmem,hfix _ hp]
    exact hin x (subset_closure hx) hp
  have haG : a ∈ G.carrier := hin _ (frontier_subset_closure ha.1)
    (χ.pos_of_mem_ball (mem_ball_self (by change 0 < r/2; positivity))).ne'
  have hsup : closure (frontier D.carrier ∩ G.carrier) ⊆ frontier D.carrier ∩ U := by
    refine (closure_minimal (t := frontier D.carrier ∩ tsupport (⇑χ)) ?_
      (isClosed_frontier.inter (isClosed_tsupport _))).trans (inter_subset_inter_right _ hχ)
    intro y hy
    refine ⟨hy.1,subset_tsupport _ ?_⟩
    intro hz
    have hyD := (hmem _).mp hy.2
    rw [hfix _ hz] at hyD
    exact hy.1.2 (D.isOpen.interior_eq.symm ▸ hyD)
  have hoff (x : Point d) (hx : x ∈ frontier D.carrier) (ho' : x ∉ frontier D.carrier ∩ U) :
      G.carrier =ᶠ[𝓝 x] D.carrier ∧ G.normal x = D.normal x := by
    have hn : x ∉ tsupport (⇑χ) := fun h => ho' ⟨hx,hχ h⟩
    have hid : ⇑e =ᶠ[𝓝 x] id := by
      filter_upwards [(isClosed_tsupport (⇑χ)).isOpen_compl.mem_nhds hn] with y hy
      exact hfix _ (image_eq_zero_of_notMem_tsupport hy)
    constructor
    · filter_upwards [hid] with y hy
      exact (hmem _).trans (by rw [hy,id_eq])
    change ‖D.pullNormal e x‖⁻¹ • D.pullNormal e x = _
    have hn' : D.pullNormal e x = D.normal x := by
      rw [pullNormal,hid.eq_of_nhds,hid.fderiv_eq,fderiv_id,ContinuousLinearMap.comp_id,
        LinearIsometryEquiv.symm_apply_apply]
      rfl
    rw [hn',D.normal_unit hx,inv_one,one_smul]
  exact ⟨⟨G,hsub,⟨a,ha.1,haG⟩,hsup,hoff⟩,ha.1,haG⟩

theorem IsPatch.enlarge (h : D.IsPatch Γ) : Nonempty (D.Enlargement Γ) := by
  obtain ⟨a,ha⟩ := h.1
  exact ⟨(h.enlarge_at ha).choose⟩

end NavierStokes.Domain
