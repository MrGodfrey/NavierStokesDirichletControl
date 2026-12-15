module

public import NavierStokes.Stress.WallGraph

/-!
# Positive graph patches and finite selection for height-independent rigid motions

The local representation is permitted to shrink a given graph once,
uniformly for all annihilating functionals. The choice of its sign and
the existence and smoothness of the graph are proved here.
-/

@[expose] public section

namespace NavierStokes.Stress.External

noncomputable section

open Set Topology Filter HarmonicJet
open scoped ContDiff RealInnerProductSpace

variable {D : Domain 3}

theorem positive_graph (K : C(Point 3, Point 3)) (hd : Differentiable ℝ K)
    (hk : ∀ y, fderiv ℝ K y (axis 2) = 0)
    (flux : (∫ y, normalSpeed D K y ∂area D) = 0)
    (hn : ¬ ∀ y, normalSpeed D K y = 0) :
    ∃ P : WallPatch D, P.SmoothNormal ∧ ContDiffOn ℝ ∞ (Subtype.val ∘ P.graph) P.U ∧
      ∀ p ∈ P.U, 0 < normalSpeed D K (P.graph p) := by
  obtain ⟨x, hp, hv⟩ := positive_vertical K hd hk (positive_of_flux K flux hn)
  have hg : ContinuousOn (fun y => ⟪D.normal y, K y⟫) (frontier D.carrier) :=
    D.normal_continuousOn.inner (𝕜 := ℝ) K.continuous.continuousOn
  have h3 : ContinuousOn (fun y => D.normal y 2) (frontier D.carrier) :=
    (EuclideanSpace.proj (𝕜 := ℝ) 2).continuous.comp_continuousOn D.normal_continuousOn
  have he : ∀ᶠ y in 𝓝[frontier D.carrier] x.val, 0 < ⟪D.normal y,K y⟫ ∧
      D.normal y 2 ≠ 0 :=
    ((hg _ x.property).eventually (lt_mem_nhds hp)).and
      ((h3 _ x.property).eventually (isOpen_ne.mem_nhds hv))
  obtain ⟨W, hw, hs⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp he
  obtain ⟨P, hP, hc, _, hu⟩ := Graph.patch_at x.property hw (fun y hy => (hs hy).2)
  exact ⟨P, hP, hc, fun p hp => (hs ⟨hu p hp, (P.graph p).property⟩).1⟩

def WallPatch.restrict (P : WallPatch D) (U : Set Plane) (ho : IsOpen U) (hne : U.Nonempty)
    (hs : U ⊆ P.U) : WallPatch D where
  U := U
  ho := ho
  hne := hne
  graph := P.graph
  cont := P.cont.mono hs
  proj p hp := P.proj p (hs hp)
  open_image := by
    have he : P.graph '' U = (P.graph '' P.U) ∩ xy ⁻¹' U := by
      ext y
      constructor
      · rintro ⟨p,hp,rfl⟩
        refine ⟨mem_image_of_mem _ (hs hp), ?_⟩
        rwa [mem_preimage, P.proj _ (hs hp)]
      rintro ⟨⟨p,hp,rfl⟩, h⟩
      rw [mem_preimage, P.proj p hp] at h
      exact mem_image_of_mem _ h
    rw [he]
    exact P.open_image.inter (ho.preimage continuous_xy)
  vertical p hp := P.vertical p (hs hp)

variable {A V : Type*} [AddCommGroup A] [Module ℝ A]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

def RepresentsLocally (T : A →ₗ[ℝ] WallGradient (Boundary D)) : Prop :=
  ∀ P : WallPatch D, ContDiffOn ℝ ∞ (Subtype.val ∘ P.graph) P.U →
    ∃ (U : Set Plane) (ho : IsOpen U) (hne : U.Nonempty) (hs : U ⊆ P.U),
      (P.restrict U ho hne hs).LocalRepresentation T

theorem finite_wall_selection [FiniteDimensional ℝ V] (K : V → C(Point 3, Point 3))
    (hd : ∀ v, Differentiable ℝ (K v)) (hk : ∀ v y, fderiv ℝ (K v) y (axis 2) = 0)
    (flux : ∀ v, (∫ y, normalSpeed D (K v) y ∂area D) = 0)
    (T : A →ₗ[ℝ] WallGradient (Boundary D)) (hl : RepresentsLocally T)
    (w : A → V →L[ℝ] ℝ) (hw : WallIdentity D K T w) :
    ∃ s : Finset A,
      let F := synthesis (fun i : ↥s => wallVector D K T w hw i.val)
      (∀ x : momentSpace D K, ∃ a : ↥s → ℝ, (∀ i, 0 ≤ a i) ∧ F a = x) ∧
      (∃ R : momentSpace D K →L[ℝ] (↥s → ℝ), ∀ x, F (R x) = x) ∧
      (∃ c : ↥s → ℝ, F c = 0 ∧ ∀ i, 1 ≤ c i) := by
  apply wall_cone_data D K T w hw
  intro v hv
  obtain ⟨P, hn, hc, hp⟩ := positive_graph (K v) (hd v) (hk v) (flux v) hv
  obtain ⟨U, ho, hne, hs, hrep⟩ := hl P hc
  exact ⟨P.restrict U ho hne hs, fun i => (hn i).mono hs, hrep, fun p h => hp p (hs h)⟩

end
end NavierStokes.Stress.External
