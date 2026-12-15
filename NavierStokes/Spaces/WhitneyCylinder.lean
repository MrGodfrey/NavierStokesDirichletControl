module

public import NavierStokes.Spaces.WhitneyLocal
public import NavierStokes.Spaces.Flatten

/-! # Local reflection across the spatial boundary, with a closed time parameter -/

@[expose] public section

open Set Filter
open scoped ContDiff Topology RealInnerProductSpace

noncomputable section

namespace NavierStokes.Domain

open Whitney

variable {d : ℕ} {D : Domain d} {a b : ℝ} {x : Point d}
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

theorem FlatChart.closure_iff (C : D.FlatChart x) {y : Point d} (hy : y ∈ C.e.source) :
    y ∈ closure D.carrier ↔ ⟪D.normal x,C.e y⟫ ≤ 0 := by
  rw [closure_eq_interior_union_frontier,D.isOpen.interior_eq,mem_union,C.inside _ hy,
    C.wall _ hy,le_iff_lt_or_eq]

def wallSide (hab : a < b) (hx : x ∈ frontier D.carrier) : Side (SpaceTime d) where
  carrier := Icc a b ×ˢ univ
  closed := isClosed_Icc.prod isClosed_univ
  convex := (convex_Icc a b).prod convex_univ
  inside := by
    obtain ⟨t,ht,ht'⟩ := exists_between hab
    exact ⟨(t,0),mem_interior_iff_mem_nhds.mpr
      ((continuous_fst.tendsto (t,(0 : Point d))).eventually
        (Icc_mem_nhds ht ht') |>.mono fun _ h => ⟨h,mem_univ _⟩)⟩
  l := (innerSL ℝ (D.normal x)) ∘L (ContinuousLinearMap.snd ℝ ℝ (Point d))
  c := 0
  v := (0,D.normal x)
  unit := by
    change ⟪D.normal x,D.normal x⟫ = 1
    rw [real_inner_self_eq_norm_sq,D.normal_unit hx,one_pow]
  shift := by
    intro y hy t
    exact ⟨by simpa using hy.1,mem_univ _⟩

theorem wall_local (hab : a < b) {p : SpaceTime d}
    (hp : p ∈ Icc a b ×ˢ closure D.carrier) {f : SpaceTime d → F}
    (hf : ContDiffOn ℝ ∞ f (Icc a b ×ˢ closure D.carrier)) :
    Local (Icc a b ×ˢ closure D.carrier) (Icc a b ×ˢ univ) f p := by
  by_cases hi : p.2 ∈ D.carrier
  · exact ⟨Prod.snd ⁻¹' D.carrier,f,D.isOpen.preimage continuous_snd,hi,
      hf.mono (fun _ h => ⟨h.1.1,subset_closure h.2⟩),fun _ _ => rfl⟩
  have hx : p.2 ∈ frontier D.carrier := ⟨hp.2,by rwa [D.isOpen.interior_eq]⟩
  obtain ⟨C⟩ := flatChart_exists hx
  let e := fun y : SpaceTime d => (y.1,C.e y.2)
  let r := fun y : SpaceTime d => (y.1,C.e.symm y.2)
  apply (wallSide hab hx).local_chart (e := e) (r := r)
    (C.e.open_source.preimage continuous_snd) (C.e.open_target.preimage continuous_snd)
    C.center (C.e.map_source C.center) _ _ _ _ _ _ hf
  · exact contDiffOn_fst.prodMk (C.smooth.comp contDiffOn_snd fun _ h => h)
  · exact contDiffOn_fst.prodMk (C.smooth_inv.comp contDiffOn_snd fun _ h => h)
  · intro y hy
    exact Prod.ext rfl (C.e.left_inv hy)
  · exact fun _ h => ⟨h.1.1,mem_univ _⟩
  · exact fun _ h => ⟨⟨h.1.1,mem_univ _⟩,(C.closure_iff h.2).mp h.1.2⟩
  · intro y hy
    refine ⟨hy.1.1.1,(C.closure_iff (C.e.map_target hy.2)).mpr ?_⟩
    rw [C.e.right_inv hy.2]
    exact hy.1.2

end NavierStokes.Domain
