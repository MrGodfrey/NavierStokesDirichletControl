module

public import NavierStokes.Stress.RigidMotion

/-!
# Sign patches and finite selection without a flux hypothesis

The only remaining premises for the real control family are the local
representation of annihilators and the wall formula for moments.
-/

@[expose] public section

namespace NavierStokes.Stress.External.Rigid

noncomputable section

open Set Topology Filter HarmonicJet
open scoped ContDiff RealInnerProductSpace

variable {D : Domain 3}

theorem sign_patch (p : Point 3) (hn : p ∉ tangentMotions D field) :
    ∃ P : WallPatch D, P.SmoothNormal ∧ ContDiffOn ℝ ∞ (Subtype.val ∘ P.graph) P.U ∧
      ∀ q ∈ P.U, 0 < normalSpeed D (field p) (P.graph q) := by
  obtain ⟨x, hp, hv⟩ := positive_vertical (field p)
    (fun y => (field_deriv p y).differentiableAt) (height_independent p) (positive_point p hn)
  have hg : ContinuousOn (fun y => ⟪D.normal y, field p y⟫) (frontier D.carrier) :=
    D.normal_continuousOn.inner (𝕜 := ℝ) (field p).continuous.continuousOn
  have h3 : ContinuousOn (fun y => D.normal y 2) (frontier D.carrier) :=
    (EuclideanSpace.proj (𝕜 := ℝ) 2).continuous.comp_continuousOn D.normal_continuousOn
  have he : ∀ᶠ y in 𝓝[frontier D.carrier] x.val, 0 < ⟪D.normal y,field p y⟫ ∧
      D.normal y 2 ≠ 0 :=
    ((hg _ x.property).eventually (lt_mem_nhds hp)).and
      ((h3 _ x.property).eventually (isOpen_ne.mem_nhds hv))
  obtain ⟨W, hw, hs⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp he
  obtain ⟨P, hP, hc, _, hu⟩ := Graph.patch_at x.property hw (fun y hy => (hs hy).2)
  exact ⟨P, hP, hc, fun q hq => (hs ⟨hu q hq, (P.graph q).property⟩).1⟩

theorem negative_patch (p : Point 3) (hn : p ∉ tangentMotions D field) :
    ∃ P : WallPatch D, P.SmoothNormal ∧ ContDiffOn ℝ ∞ (Subtype.val ∘ P.graph) P.U ∧
      ∀ q ∈ P.U, normalSpeed D (field p) (P.graph q) < 0 := by
  have he (y : Boundary D) : normalSpeed D (field (-p)) y = -normalSpeed D (field p) y := by
    change ⟪D.normal y.val,base (-p) + (-p) 2 • turn y.val⟫ =
      -⟪D.normal y.val,base p + p 2 • turn y.val⟫
    simp [base,inner_add_right,real_inner_smul_right,add_comm]
  have hn' : -p ∉ tangentMotions D field := by
    intro h
    exact hn fun y => neg_eq_zero.mp ((he y).symm.trans (h y))
  obtain ⟨P, hP, hc, hu⟩ := sign_patch (-p) hn'
  exact ⟨P,hP,hc,fun q hq => neg_pos.mp ((he _).symm ▸ hu q hq)⟩

theorem finite_selection {A : Type*} [AddCommGroup A] [Module ℝ A]
    (T : A →ₗ[ℝ] WallGradient (Boundary D)) (hl : RepresentsLocally T)
    (w : A → Point 3 →L[ℝ] ℝ) (hw : WallIdentity D field T w) :
    ∃ s : Finset A,
      let F := synthesis (fun i : ↥s => wallVector D field T w hw i.val)
      (∀ x : momentSpace D field, ∃ a : ↥s → ℝ, (∀ i, 0 ≤ a i) ∧ F a = x) ∧
      (∃ R : momentSpace D field →L[ℝ] (↥s → ℝ), ∀ x, F (R x) = x) ∧
      (∃ c : ↥s → ℝ, F c = 0 ∧ ∀ i, 1 ≤ c i) := by
  apply wall_cone_data D field T w hw
  intro p hp
  obtain ⟨P, hn, hc, hpos⟩ := sign_patch p hp
  obtain ⟨U, ho, hne, hs, hrep⟩ := hl P hc
  exact ⟨P.restrict U ho hne hs, fun i => (hn i).mono hs, hrep, fun q h => hpos q (hs h)⟩

end
end NavierStokes.Stress.External.Rigid
