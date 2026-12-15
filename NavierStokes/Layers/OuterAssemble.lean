module

public import NavierStokes.Layers.OuterResponse
import Mathlib.Tactic.Abel

/-! # The exact global force and the residual after adding the layers -/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
noncomputable section

namespace NavierStokes.Layers

open Domain Domain.TubeWidth

variable {d : ℕ} {J K : Type} {ε κ t θ : ℝ}

variable {D : Domain d} {Q : Set (Point d)} {x y : D.VGraph} {δ s : ℝ} {Y : Family d}
   (H : OuterResponse D Q ε x y Y) (L : LayerResponse D ε κ Y)

theorem split_pressure {U V : Flow d} {p q : ℝ → Point d → ℝ}
    (hp : ContDiff ℝ ∞ (p t)) (hq : ContDiff ℝ ∞ (q t)) (z : Point d) :
    D.pointNS (U+V) (p+q) t z =
      D.pointNS U p t z + (D.pointNS (U+V) q t z - D.pointNS U 0 t z) := by
  have hg : gradient ((p+q) t) z = gradient (p t) z + gradient (q t) z := by
    rw [Pi.add_apply,gradient,fderiv_add (hp.differentiable (by simp) z)
      (hq.differentiable (by simp) z),map_add]
    rfl
  have h0 : gradient ((0 : ℝ → Point d → ℝ) t) z = 0 := by simp [gradient]
  unfold pointNS
  rw [hg,h0]
  abel

namespace OuterResponse

include H L in
theorem with_layer (hδ : 0 < δ) (hδ' : δ ≤ 1) :
    ContDiff ℝ ∞ (Y δ + L.L δ).uncurry ∧
    ContDiff ℝ ∞ (H.p δ + L.P δ).uncurry ∧
    (∀ t ∈ Icc 0 ε, ∀ z ∈ D.carrier, Piola.div ((Y δ + L.L δ) t) z = 0) ∧
    (∀ t ∈ Icc 0 ε, ∀ z ∈ frontier D.carrier, (Y δ + L.L δ) t z = 0) :=
  ⟨(H.sol.1 δ).add (L.layer δ hδ hδ'),(H.pressure δ).add (L.pressure δ hδ hδ'),
    by
      intro t ht z hz
      change Piola.div (Y δ t + L.L δ t) z = 0
      rw [Piola.div,fderiv_add ((flow_slice (H.sol.1 δ) t).differentiable (by simp) z)
        ((flow_slice (L.layer δ hδ hδ') t).differentiable (by simp) z),map_add,← Piola.div,
        ← Piola.div,H.sol.2 δ t ht z hz,L.div δ hδ hδ' t ht z hz,zero_add],
    L.wall δ hδ hδ'⟩

theorem residual_exists (hδ : 0 < δ) (hδ' : δ ≤ 1) :
    ∃ R : SpaceTime d → Point d, Continuous R ∧ ∀ t ∈ Icc 0 ε, ∀ z ∈ D.carrier,
      D.pointNS (Y δ + L.L δ) (H.p δ + L.P δ) t z = H.F δ (t,z) + R (t,z) := by
  obtain ⟨hU,hp,_⟩ := H.with_layer L hδ hδ'
  have hn := D.closedNS_joint hU.contDiffOn hp.contDiffOn
  obtain ⟨R,hR,_,he⟩ := D.extend_cylinder (a := 0) (b := ε)
    (hn.mono (prod_mono (subset_univ _) (Subset.refl _)))
  refine ⟨R-H.F δ,hR.continuous.sub (H.smooth δ).continuous,fun t ht z hz => ?_⟩
  rw [Pi.sub_apply,add_sub_cancel,← D.closedNS_eq _ _ t hz]
  exact @he (t,z) ⟨ht,subset_closure hz⟩

theorem residual_estimate :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ δ, 0 < δ → δ ≤ 1 → ∀ R : SpaceTime d → Point d,
      (∀ t ∈ Icc 0 ε, ∀ z ∈ D.carrier,
        D.pointNS (Y δ + L.L δ) (H.p δ + L.P δ) t z = H.F δ (t,z) + R (t,z)) →
      ∀ t ∈ Icc 0 ε, ∀ z ∈ D.carrier,
        ‖R (t,z)‖ ≤ δ * A + L.C * envelope D L.α δ z := by
  obtain ⟨A,hA,ha⟩ := H.residual
  refine ⟨A,hA,fun δ hδ hδ' R he t ht z hz => ?_⟩
  have h := he t ht z hz
  rw [split_pressure (flow_slice (H.pressure δ) t)
    (flow_slice (L.pressure δ hδ hδ') t)] at h
  have hm : R (t,z) = D.pointNS (Y δ) (H.p δ) t z - H.F δ (t,z) +
      (D.pointNS (Y δ + L.L δ) (L.P δ) t z - D.pointNS (Y δ) 0 t z) := by
    rw [← add_sub_right_comm,h]
    abel
  rw [hm]
  exact (norm_add_le _ _).trans (add_le_add (ha δ hδ hδ' t ht z hz)
    (L.residual δ hδ hδ' t ht z hz))

theorem common_tail :
    ∃ s ∈ Ico 0 ε, ∀ δ, 0 < δ → δ ≤ 1 →
      (⇑(D.VEmbed x) =ᵐ[D.bulk] (Y δ + L.L δ) 0) ∧
      (⇑(D.VEmbed y) =ᵐ[D.bulk] (Y δ + L.L δ) ε) ∧
      ∀ t ∈ Ioo s ε, ∀ z ∈ D.carrier, (Y δ + L.L δ) t z = H.U t z ∧
        fderiv ℝ ((Y δ + L.L δ) t) z = fderiv ℝ (H.U t) z ∧
        D.pointNS (Y δ + L.L δ) (H.p δ + L.P δ) t z = H.F δ (t,z) := by
  obtain ⟨s,hs,hs'⟩ := H.tail
  obtain ⟨r,hr,hr'⟩ := L.final
  refine ⟨max s r,⟨hs.1.trans (le_max_left ..),max_lt hs.2 hr.2⟩,fun δ hδ hδ' => ⟨?_,?_,?_⟩⟩
  · filter_upwards [H.initial δ,ae_restrict_mem D.isOpen.measurableSet] with z hz hm
    rw [Pi.add_apply,Pi.add_apply,L.initial δ hδ hδ' (subset_closure hm),Pi.zero_apply,
      add_zero,hz]
  · filter_upwards [H.terminal δ,ae_restrict_mem D.isOpen.measurableSet] with z hz hm
    rw [Pi.add_apply,Pi.add_apply,(hr' δ hδ hδ' ε ⟨hr.2,le_rfl⟩).1 (subset_closure hm),
      Pi.zero_apply,add_zero,hz]
  · intro t ht z hz
    have h₁ := hs' t ⟨(le_max_left ..).trans_lt ht.1,ht.2.le⟩ δ
    have h₂ : t ∈ Ioo r ε := ⟨(le_max_right ..).trans_lt ht.1,ht.2⟩
    have h₃ := hr' δ hδ hδ' t ⟨h₂.1,h₂.2.le⟩
    have h₄ : (Y δ + L.L δ) t =ᶠ[𝓝 z] H.U t := by
      filter_upwards [D.isOpen.mem_nhds hz] with w hw
      rw [Pi.add_apply,Pi.add_apply,h₁.1,h₃.1 (subset_closure hw),Pi.zero_apply,add_zero]
    refine ⟨h₄.eq_of_nhds,h₄.fderiv_eq,?_⟩
    have htime : (fun u => (Y δ + L.L δ) u z) =ᶠ[𝓝 t] (fun u => Y δ u z) := by
      filter_upwards [isOpen_Ioo.mem_nhds h₂] with u h
      rw [Pi.add_apply,Pi.add_apply,(hr' δ hδ hδ' u ⟨h.1,h.2.le⟩).1 (subset_closure hz),
        Pi.zero_apply,add_zero]
    have hp : (H.p δ + L.P δ) t =ᶠ[𝓝 z] H.p δ t := by
      filter_upwards [D.isOpen.mem_nhds hz] with w hw
      rw [Pi.add_apply,Pi.add_apply,h₃.2 (subset_closure hw),Pi.zero_apply,add_zero]
    have he : (Y δ + L.L δ) t =ᶠ[𝓝 z] Y δ t := h₁.1.symm ▸ h₄
    have hl : D.vectorLaplace ((Y δ + L.L δ) t) z = D.vectorLaplace (Y δ t) z := by
      rw [D.vectorLaplace_eq _ hz,D.vectorLaplace_eq _ hz]
      apply Finset.sum_congr rfl
      intro i _
      have hi : (fun y => fderiv ℝ ((Y δ + L.L δ) t) y (axis i)) =ᶠ[𝓝 z]
          fun y => fderiv ℝ (Y δ t) y (axis i) :=
        he.eventuallyEq_nhds.mono fun _ h => DFunLike.congr_fun h.fderiv_eq _
      rw [hi.fderiv_eq]
    rw [← h₁.2 z hz,pointNS,htime.deriv_eq,hl,he.fderiv_eq,he.eq_of_nhds,hp.gradient_eq]
    rfl

end OuterResponse

end NavierStokes.Layers
