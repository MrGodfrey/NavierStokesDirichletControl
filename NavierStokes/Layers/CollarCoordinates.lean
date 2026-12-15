module

public import NavierStokes.Layers.CollarUniform

/-! # The signed normal coordinate and smooth projection to the wall -/

@[expose] public section
noncomputable section

open Set Filter
open scoped RealInnerProductSpace ContDiff Topology

namespace NavierStokes.Domain.TubeWidth

variable {d : ℕ} {D : Domain d} (T : D.TubeWidth)

def tube : Set (Point d) :=
  {z | ∃ p : ℝ × Point d, |p.1| < T.radius ∧ p.2 ∈ frontier D.carrier ∧
    D.tubePoint p.1 p.2 = z}

def coords (z : Point d) : ℝ × Point d := by
  classical
  exact if h : z ∈ T.tube then h.choose else 0

def depth (z : Point d) : ℝ := (T.coords z).1
def foot (z : Point d) : Point d := (T.coords z).2

theorem tubePoint_mem {r : ℝ} {y : Point d} (hr : |r| < T.radius)
    (hy : y ∈ frontier D.carrier) : D.tubePoint r y ∈ T.tube :=
  ⟨(r,y),hr,hy,rfl⟩

theorem wall_subset : frontier D.carrier ⊆ T.tube := by
  intro y hy
  simpa using T.tubePoint_mem (r := 0) (by simpa using T.pos) hy

variable {z : Point d}

theorem coords_spec (hz : z ∈ T.tube) :
    |T.depth z| < T.radius ∧ T.foot z ∈ frontier D.carrier ∧
      D.tubePoint (T.depth z) (T.foot z) = z := by
  simp only [depth,foot,coords,dite_eq_left hz]
  exact hz.choose_spec

theorem depth_lt (hz : z ∈ T.tube) : |T.depth z| < T.radius := (T.coords_spec hz).1

theorem foot_mem (hz : z ∈ T.tube) : T.foot z ∈ frontier D.carrier := (T.coords_spec hz).2.1

theorem tubePoint_coords (hz : z ∈ T.tube) : D.tubePoint (T.depth z) (T.foot z) = z :=
  (T.coords_spec hz).2.2

theorem coords_tubePoint {r : ℝ} {y : Point d} (hr : |r| < T.radius)
    (hy : y ∈ frontier D.carrier) : T.coords (D.tubePoint r y) = (r,y) := by
  have hz := T.tubePoint_mem hr hy
  exact T.inj (T.depth_lt hz) hr (T.foot_mem hz) hy (T.tubePoint_coords hz)

theorem depth_tubePoint {r : ℝ} {y : Point d} (hr : |r| < T.radius)
    (hy : y ∈ frontier D.carrier) : T.depth (D.tubePoint r y) = r :=
  congrArg Prod.fst (T.coords_tubePoint hr hy)

theorem foot_tubePoint {r : ℝ} {y : Point d} (hr : |r| < T.radius)
    (hy : y ∈ frontier D.carrier) : T.foot (D.tubePoint r y) = y :=
  congrArg Prod.snd (T.coords_tubePoint hr hy)

theorem depth_wall {y : Point d} (hy : y ∈ frontier D.carrier) : T.depth y = 0 := by
  simpa using T.depth_tubePoint (r := 0) (by simpa using T.pos) hy

theorem foot_wall {y : Point d} (hy : y ∈ frontier D.carrier) : T.foot y = y := by
  simpa using T.foot_tubePoint (r := 0) (by simpa using T.pos) hy

theorem smooth_patch (hz : z ∈ T.tube) : ContDiffAt ℝ ∞ T.coords z ∧ T.tube ∈ 𝓝 z := by
  obtain ⟨L,he,hL⟩ := T.localBranch (T.depth_lt hz) (T.foot_mem hz)
  rw [T.tubePoint_coords hz] at he hL
  have hb : ∀ᶠ w in 𝓝 z, |(L w).1| < T.radius :=
    hL.1.continuousAt.fst.abs.eventually (gt_mem_nhds (by change |(L z).1| < T.radius;rw [he];exact T.depth_lt hz))
  have ha : ∀ᶠ w in 𝓝 z, T.coords w = L w ∧ w ∈ T.tube := by
    filter_upwards [hb,hL.2] with w hw h
    have hu := T.coords_tubePoint hw h.1
    rw [h.2] at hu
    exact ⟨hu,L w,hw,h⟩
  exact ⟨hL.1.congr_of_eventuallyEq (ha.mono fun _ h => h.1),ha.mono fun _ h => h.2⟩

theorem isOpen_tube : IsOpen T.tube := isOpen_iff_mem_nhds.mpr fun _ hz => (T.smooth_patch hz).2

theorem depth_smooth (hz : z ∈ T.tube) : ContDiffAt ℝ ∞ T.depth z :=
  contDiffAt_fst.comp z (T.smooth_patch hz).1

theorem foot_smooth (hz : z ∈ T.tube) : ContDiffAt ℝ ∞ T.foot z :=
  contDiffAt_snd.comp z (T.smooth_patch hz).1

end NavierStokes.Domain.TubeWidth
