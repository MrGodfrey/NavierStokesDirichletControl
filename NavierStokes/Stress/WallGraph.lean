module

public import NavierStokes.Stress.WallVertical
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Tactic.FinCases

/-!
# Graph patches transverse to the vertical direction

Modify a flattening chart only in the vertical coordinate, leaving the
horizontal projection unchanged. The derivative stays the identity at the
base point. The inverse maps a tilted plane to the wall.
-/

@[expose] public section

namespace NavierStokes.Stress.External

noncomputable section

open Set Topology Filter HarmonicJet InnerProductSpace
open scoped ContDiff RealInnerProductSpace

namespace Graph

def embedXY : Plane →L[ℝ] Point 3 :=
  (EuclideanSpace.proj 0).smulRight (axis 0) + (EuclideanSpace.proj 1).smulRight (axis 1)

theorem project_embed (p : Plane) : projectXY (embedXY p) = p := by
  change projectXY (p 0 • axis 0 + p 1 • axis 1) = p
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [projectXY, axis, EuclideanSpace.single, EuclideanSpace.proj]

theorem embed_project (y : Point 3) : embedXY (projectXY y) + y 2 • axis 2 = y := by
  change embedXY (y 0 • axis 0 + y 1 • axis 1) + y 2 • axis 2 = y
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [embedXY, axis, EuclideanSpace.single, EuclideanSpace.proj]

def vertical (n : Point 3) : Point 3 →L[ℝ] Point 3 :=
  (innerSL ℝ n).smulRight ((n 2)⁻¹ • axis 2)

def tilt (n : Point 3) : Plane →L[ℝ] Point 3 :=
  embedXY - (vertical n).comp embedXY

variable {n : Point 3}

theorem project_vertical (n v : Point 3) : projectXY (vertical n v) = 0 := by
  have hz : projectXY (axis 2) = 0 := by
    change (axis 2 : Point 3) 0 • axis 0 + (axis 2 : Point 3) 1 • axis 1 = (0 : Plane)
    simp [axis, EuclideanSpace.single]
  simp [vertical, hz]

theorem project_tilt (n : Point 3) (p : Plane) : projectXY (tilt n p) = p := by
  simp [tilt, project_embed, project_vertical]

theorem vertical_axis (hn : n 2 ≠ 0) : vertical n (axis 2) = axis 2 := by
  have he : ⟪n,axis 2⟫ = n 2 := by
    rw [real_inner_comm, axis, EuclideanSpace.inner_single_left]
    simp
  change ⟪n,axis 2⟫ • (n 2)⁻¹ • axis 2 = _
  rw [he, smul_inv_smul₀ hn]

theorem tilt_project (hn : n 2 ≠ 0) (y : Point 3) :
    tilt n (projectXY y) = y - vertical n y := by
  change embedXY (projectXY y) - vertical n (embedXY (projectXY y)) = _
  rw [eq_sub_iff_add_eq.mpr (embed_project y), map_sub, map_smul, vertical_axis hn]
  abel

theorem vertical_zero (hn : n 2 ≠ 0) (v : Point 3) :
    vertical n v = 0 ↔ ⟪n,v⟫ = 0 := by
  have h : (axis 2 : Point 3) ≠ 0 := by simp [axis]
  change ⟪n,v⟫ • (n 2)⁻¹ • axis 2 = 0 ↔ _
  simp [smul_eq_zero, hn, h]

variable {D : Domain 3} {x : Point 3}

def changeZ (P : D.FlatChart x) : Point 3 → Point 3 :=
  id + (vertical (D.normal x)) ∘ (⇑P.e - id)

theorem changeZ_deriv (P : D.FlatChart x) :
    HasFDerivAt (changeZ P) (ContinuousLinearMap.id ℝ _) x := by
  have h := (hasFDerivAt_id (𝕜 := ℝ) x).add
    ((vertical (D.normal x)).hasFDerivAt.comp x (P.derivative.sub (hasFDerivAt_id x)))
  simpa [changeZ] using h

theorem project_changeZ (P : D.FlatChart x) (y : Point 3) :
    projectXY (changeZ P y) = projectXY y := by simp [changeZ, project_vertical]

theorem changeZ_wall (P : D.FlatChart x) (hn : D.normal x 2 ≠ 0) (y : Point 3)
    (hy : y ∈ P.e.source) :
    y ∈ frontier D.carrier ↔ changeZ P y = tilt (D.normal x) (projectXY y) := by
  rw [P.wall y hy, ← vertical_zero hn, tilt_project hn]
  change _ ↔ y + vertical (D.normal x) (P.e y - y) = _
  rw [map_sub, ← add_sub_assoc, sub_left_inj, add_eq_left]

theorem chart (P : D.FlatChart x) {W : Set (Point 3)} (hw : W ∈ 𝓝 x) :
    ∃ e : OpenPartialHomeomorph (Point 3) (Point 3), ⇑e = changeZ P ∧ x ∈ e.source ∧
      e.source ⊆ P.e.source ∩ W ∧ ContDiffOn ℝ ∞ e.symm e.target := by
  have hs : ContDiffOn ℝ ∞ (changeZ P) P.e.source :=
    contDiffOn_id.add ((vertical _).contDiff.comp_contDiffOn (P.smooth.sub contDiffOn_id))
  have hc := hs.contDiffAt (P.e.open_source.mem_nhds P.center)
  let A := ContinuousLinearEquiv.refl ℝ (Point 3)
  have ha : HasFDerivAt (changeZ P) (A : Point 3 →L[ℝ] Point 3) x := changeZ_deriv P
  have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  let g := hc.toOpenPartialHomeomorph _ ha hn
  have hg : x ∈ g.source := hc.mem_toOpenPartialHomeomorph_source ha hn
  have hi : (fderiv ℝ (changeZ P) x).IsInvertible := ⟨A, ha.fderiv.symm⟩
  have hv : P.e.source ∩ W ∩ {y | (fderiv ℝ (changeZ P) y).IsInvertible} ∈ 𝓝 x :=
    inter_mem (inter_mem (P.e.open_source.mem_nhds P.center) hw)
      ((hc.continuousAt_fderiv hn).eventually hi.eventually_nhds)
  obtain ⟨U, hu, ho, hx⟩ := mem_nhds_iff.mp hv
  let e := g.restrOpen U ho
  refine ⟨e, rfl, ⟨hg,hx⟩, fun _ hy => (hu hy.2).1, ?_⟩
  intro y hy
  have h := hu (e.map_target hy).2
  have hf : ContDiffAt ℝ ∞ e (e.symm y) := hs.contDiffAt (P.e.open_source.mem_nhds h.1.1)
  obtain ⟨B, hb⟩ := h.2
  have hd : HasFDerivAt e (B : Point 3 →L[ℝ] Point 3) (e.symm y) := by
    rw [hb]
    exact (hf.differentiableAt hn).hasFDerivAt
  exact (e.contDiffAt_symm hy hd hf).contDiffWithinAt

theorem patch_at (hx : x ∈ frontier D.carrier) {W : Set (Point 3)} (hw : W ∈ 𝓝 x)
    (hv : ∀ y ∈ W ∩ frontier D.carrier, D.normal y 2 ≠ 0) :
    ∃ P : WallPatch D, P.SmoothNormal ∧ ContDiffOn ℝ ∞ (Subtype.val ∘ P.graph) P.U ∧
      (⟨x,hx⟩ : Boundary D) ∈ P.graph '' P.U ∧ ∀ p ∈ P.U, (P.graph p).val ∈ W := by
  classical
  obtain ⟨B⟩ := Domain.flatChart_exists hx
  obtain ⟨e, he, hxe, hsub, hs⟩ := chart B hw
  have hn := hv x ⟨mem_of_mem_nhds hw, hx⟩
  let L := tilt (D.normal x)
  have wall (y) (hy : y ∈ e.source) :
      y ∈ frontier D.carrier ↔ e y = L (projectXY y) := by
    rw [he]
    exact changeZ_wall B hn y (hsub hy).1
  let U := L ⁻¹' e.target
  have hu : IsOpen U := e.open_target.preimage L.continuous
  have h0 : projectXY x ∈ U := by
    change L (projectXY x) ∈ e.target
    rw [← (wall x hxe).mp hx]
    exact e.map_source hxe
  let g := e.symm ∘ L
  have hg : ContDiffOn ℝ ∞ g U := hs.comp L.contDiff.contDiffOn (fun _ h => h)
  have hsrc (p) (hp : p ∈ U) : g p ∈ e.source := e.map_target hp
  have hr (p) (hp : p ∈ U) : e (g p) = L p := e.right_inv hp
  have hpj (p) (hp : p ∈ U) : projectXY (g p) = p := by
    rw [← project_changeZ B, ← he, hr p hp]
    exact project_tilt _ _
  have hwall (p) (hp : p ∈ U) : g p ∈ frontier D.carrier :=
    (wall _ (hsrc p hp)).mpr (by rw [hr p hp, hpj p hp])
  let G : Plane → Boundary D := fun p => if hp : p ∈ U then ⟨g p,hwall p hp⟩ else ⟨x,hx⟩
  have hG (p) (hp : p ∈ U) : (G p).val = g p := by simp [G, hp]
  have hGs : ContDiffOn ℝ ∞ (Subtype.val ∘ G) U := hg.congr hG
  have hW (p) (hp : p ∈ U) : (G p).val ∈ W := by
    rw [hG p hp]
    exact (hsub (hsrc p hp)).2
  have him : G '' U = Subtype.val ⁻¹' e.source := by
    ext y
    constructor
    · rintro ⟨p,hp,rfl⟩
      change (G p).val ∈ e.source
      rw [hG p hp]
      exact hsrc _ hp
    intro hy
    have hye := (wall y.val hy).mp y.property
    have hp : projectXY y.val ∈ U := by
      change L (projectXY y.val) ∈ e.target
      rw [← hye]
      exact e.map_source hy
    refine ⟨_, hp, Subtype.ext ?_⟩
    rw [hG _ hp, show g = e.symm ∘ L from rfl, Function.comp_apply, ← hye, e.left_inv hy]
  let P : WallPatch D := ⟨U, hu, ⟨_,h0⟩, G,
    Topology.IsInducing.subtypeVal.continuousOn_iff.mpr hGs.continuousOn,
    fun p hp => by rw [← projectXY_val, hG p hp, hpj p hp],
    him.symm ▸ e.open_source.preimage continuous_subtype_val,
    fun p hp => hv _ ⟨hW p hp,(G p).property⟩⟩
  refine ⟨P, ?_, hGs, ?_, hW⟩
  · intro i
    have hh := D.normal_contDiffOn.comp hGs (fun y _ => (G y).property)
    exact (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp_contDiffOn hh
  · change (⟨x,hx⟩ : Boundary D) ∈ G '' U
    rw [him]
    exact hxe

end Graph
end
end NavierStokes.Stress.External
