module

public import NavierStokes.Layers.CollarLocal

/-! # A uniform tubular width from compactness of the wall and of its square -/

@[expose] public section
noncomputable section

open Set Filter Metric
open scoped RealInnerProductSpace ContDiff Topology

namespace NavierStokes.Domain

variable {d : ℕ} (D : Domain d)

theorem tube_branches :
    ∀ᶠ r in 𝓝 (0 : ℝ), ∀ y ∈ frontier D.carrier, ∃ L,
      L (D.tubePoint r y) = (r,y) ∧ D.TubeBranch L (D.tubePoint r y) := by
  have h : ∀ᶠ r in 𝓝 (0 : ℝ), ∀ y ∈ frontier D.carrier, y ∈ frontier D.carrier →
      ∃ L, L (D.tubePoint r y) = (r,y) ∧ D.TubeBranch L (D.tubePoint r y) := by
    apply D.compact_boundary.eventually_forall_of_forall_eventually
    intro x hx
    obtain ⟨L,hL⟩ := FlatChart.tube_branch hx
    filter_upwards [hL] with z hz
    exact fun hy => ⟨L,hz hy⟩
  exact h.mono fun _ hr y hy => hr y hy hy

theorem tube_separated :
    ∀ᶠ p in 𝓝 ((0,0) : ℝ × ℝ), ∀ z ∈ frontier D.carrier ×ˢ frontier D.carrier,
      D.tubePoint p.1 z.1 = D.tubePoint p.2 z.2 → (p.1,z.1) = (p.2,z.2) := by
  let K := frontier D.carrier ×ˢ frontier D.carrier
  let P := fun (p : ℝ × ℝ) (z : Point d × Point d) =>
    z ∈ K → D.tubePoint p.1 z.1 = D.tubePoint p.2 z.2 → (p.1,z.1) = (p.2,z.2)
  suffices h : ∀ᶠ p in 𝓝 ((0,0) : ℝ × ℝ), ∀ z ∈ K, P p z from
    h.mono fun _ hp z hz => hp z hz hz
  apply (D.compact_boundary.prod D.compact_boundary).eventually_forall_of_forall_eventually
  rintro ⟨x,y⟩ hxy
  let A := fun z : (ℝ × ℝ) × (Point d × Point d) => (z.1.1,z.2.1)
  let B := fun z : (ℝ × ℝ) × (Point d × Point d) => (z.1.2,z.2.2)
  have ha : Continuous A := (continuous_fst.comp continuous_fst).prodMk
    (continuous_fst.comp continuous_snd)
  have hb : Continuous B := (continuous_snd.comp continuous_fst).prodMk
    (continuous_snd.comp continuous_snd)
  by_cases he : x = y
  · subst y
    obtain ⟨L,hL⟩ := FlatChart.tube_branch (D := D) (x := x) hxy.1
    filter_upwards [(ha.tendsto ((0,0),(x,x))).eventually hL,
      (hb.tendsto ((0,0),(x,x))).eventually hL] with z hz hw
    intro h h'
    exact (hz h.1).1.symm.trans ((congrArg L h').trans (hw h.2).1)
  · let V := {z | D.tubePoint.uncurry (A z) ≠ D.tubePoint.uncurry (B z)}
    have ho : IsOpen V := isOpen_ne_fun (D.tubePoint_smooth.continuous.comp ha)
      (D.tubePoint_smooth.continuous.comp hb)
    have hv : ((0,0),(x,y)) ∈ V := by simpa [V,A,B] using he
    filter_upwards [ho.eventually_mem hv] with z hz
    exact fun _ h => False.elim (hz h)

structure TubeWidth (D : Domain d) where
  radius : ℝ
  pos : 0 < radius
  inj : ∀ {r s : ℝ} {y z : Point d}, |r| < radius → |s| < radius →
    y ∈ frontier D.carrier → z ∈ frontier D.carrier →
    D.tubePoint r y = D.tubePoint s z → (r,y) = (s,z)
  localBranch : ∀ {r : ℝ} {y : Point d}, |r| < radius → y ∈ frontier D.carrier →
    ∃ L, L (D.tubePoint r y) = (r,y) ∧ D.TubeBranch L (D.tubePoint r y)

theorem tubeWidth_exists : Nonempty D.TubeWidth := by
  obtain ⟨a,ha,ha'⟩ := Metric.mem_nhds_iff.mp D.tube_branches
  obtain ⟨b,hb,hb'⟩ := Metric.mem_nhds_iff.mp D.tube_separated
  refine ⟨min a b,lt_min ha hb,?_,?_⟩
  · intro r s y z hr hs hy hz he
    have hp : (r,s) ∈ ball ((0,0) : ℝ × ℝ) b := by
      simp only [mem_ball,Prod.dist_eq,Real.dist_eq,sub_zero,max_lt_iff]
      exact ⟨(lt_min_iff.mp hr).2,(lt_min_iff.mp hs).2⟩
    exact hb' hp (y,z) ⟨hy,hz⟩ he
  · intro r y hr hy
    have hp : r ∈ ball (0 : ℝ) a := by simpa [mem_ball,Real.dist_eq] using (lt_min_iff.mp hr).1
    exact ha' hp y hy

end NavierStokes.Domain
