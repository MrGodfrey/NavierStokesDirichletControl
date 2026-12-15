module

public import NavierStokes.Spaces.WhitneyCylinder

/-! # Continuation across both endpoints of a closed time interval -/

@[expose] public section

open Set Filter
open scoped ContDiff Topology

noncomputable section

namespace NavierStokes.Domain

open Whitney

variable {d : ℕ} {D : Domain d} {a b : ℝ} {p : SpaceTime d}
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

def pastSide (d : ℕ) (a : ℝ) : Side (SpaceTime d) where
  carrier := univ
  closed := isClosed_univ
  convex := convex_univ
  inside := by simp
  l := -ContinuousLinearMap.fst ℝ ℝ (Point d)
  c := -a
  v := (-1,0)
  unit := by simp
  shift := fun _ _ _ => mem_univ _

def futureSide (d : ℕ) (b : ℝ) : Side (SpaceTime d) where
  carrier := univ
  closed := isClosed_univ
  convex := convex_univ
  inside := by simp
  l := ContinuousLinearMap.fst ℝ ℝ (Point d)
  c := b
  v := (1,0)
  unit := rfl
  shift := fun _ _ _ => mem_univ _

theorem time_local (hab : a < b) (g : SpaceTime d → F) (V : Set (SpaceTime d))
    (ho : IsOpen V) (hp : p ∈ V) (hg : ContDiffOn ℝ ∞ g ((Icc a b ×ˢ univ) ∩ V)) :
    Local (Icc a b ×ˢ univ) univ g p := by
  rcases lt_or_ge p.1 b with h | h
  · have hV := ho.inter (isOpen_Iio (a := b) |>.preimage (continuous_fst (Y := Point d)))
    have hm : (pastSide d a).lower ∩ (V ∩ Prod.fst ⁻¹' Iio b) ⊆ (Icc a b ×ˢ univ) ∩ V :=
      fun _ hy => ⟨⟨⟨neg_le_neg_iff.mp hy.1.2,le_of_lt hy.2.2⟩,mem_univ _⟩,hy.2.1⟩
    obtain ⟨U,G,hU,hpU,hG,he⟩ := (pastSide d a).local_extension hV ⟨hp,h⟩ (hg.mono hm)
    exact ⟨U,G,hU,hpU,hG,fun y hy => he ⟨⟨mem_univ _,neg_le_neg hy.1.1.1⟩,hy.2⟩⟩
  · have hV := ho.inter (isOpen_Ioi (a := a) |>.preimage (continuous_fst (Y := Point d)))
    have hm : (futureSide d b).lower ∩ (V ∩ Prod.fst ⁻¹' Ioi a) ⊆ (Icc a b ×ˢ univ) ∩ V :=
      fun _ hy => ⟨⟨⟨le_of_lt hy.2.2,hy.1.2⟩,mem_univ _⟩,hy.2.1⟩
    obtain ⟨U,G,hU,hpU,hG,he⟩ := (futureSide d b).local_extension hV
      ⟨hp,hab.trans_le h⟩ (hg.mono hm)
    exact ⟨U,G,hU,hpU,hG,fun _ hy => he ⟨⟨mem_univ _,hy.1.1.2⟩,hy.2⟩⟩

theorem extend_cylinder_lt (D : Domain d) (hab : a < b) {f : SpaceTime d → F}
    (hf : ContDiffOn ℝ ∞ f (Icc a b ×ˢ closure D.carrier)) :
    ∃ g : SpaceTime d → F, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧
      EqOn f g (Icc a b ×ˢ closure D.carrier) :=
  assemble (isCompact_Icc.prod D.compact_closure) fun _ hp =>
    (wall_local hab hp hf).trans (prod_mono Subset.rfl (subset_univ _)) (time_local hab)

end NavierStokes.Domain
