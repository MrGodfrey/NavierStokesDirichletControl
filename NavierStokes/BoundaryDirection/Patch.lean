module

public import NavierStokes.BoundaryDirection.TraceJet
public import NavierStokes.BoundaryDirection.Modes
import Mathlib.Tactic.Linarith

/-! # A common smaller patch for all modes and all iteration windows -/

@[expose] public section

open Set Filter
open scoped ContDiff RealInnerProductSpace Topology
noncomputable section

namespace NavierStokes.BoundaryDirection

open Domain NormalWave

variable {d : ℕ} {D : Domain d} {T : D.TubeWidth} {z x : Point d}
    {Γ : Set (Point d)}

theorem core_inside (T : D.TubeWidth) (hz : z ∈ frontier D.carrier) :
    z ∈ interior T.core := by
  apply mem_interior_iff_mem_nhds.mpr
  have ht := T.wall_subset hz
  have hs : |T.depth z| < T.radius / 2 := by
    rw [T.depth_wall hz,abs_zero]
    exact half_pos T.pos
  filter_upwards [T.isOpen_tube.eventually_mem ht,
    (T.depth_smooth ht).continuousAt.abs.eventually (gt_mem_nhds hs)] with x hx he
  exact T.to_core hx he.le

variable [Fintype (Index D z)]

structure Patch (T : D.TubeWidth) (z : Point d) [Fintype (Index D z)]
    (Γ : Set (Point d)) extends Frame T z where
  wall : z ∈ frontier D.carrier
  χ : Point d → ℝ
  regular : ContDiff ℝ ∞ χ
  bounded : HasCompactSupport χ
  inside : tsupport χ ⊆ area ∩ T.core
  subset : tsupport χ ∩ frontier D.carrier ⊆ Γ
  plateau : z ∈ interior {y | χ y = 1}

theorem patch_exists (T : D.TubeWidth) (hΓ : D.IsPatch Γ) (hz : z ∈ Γ) :
    Nonempty (Patch T z Γ) := by
  have h := hΓ.subset hz
  obtain ⟨S⟩ := frame_exists T h
  obtain ⟨_,U,hU,rfl⟩ := hΓ
  obtain ⟨χ,V,hχ,hc,hs,_,hV,hzV,he⟩ := smooth_plateau isCompact_singleton
    ((S.isOpen.inter isOpen_interior).inter hU)
    (singleton_subset_iff.mpr (show z ∈ (S.area ∩ interior T.core) ∩ U from
      ⟨⟨S.center,core_inside T h⟩,hz.2⟩))
  refine ⟨⟨S,h,χ,hχ,hc,fun x hx => ⟨(hs hx).1.1,interior_subset (hs hx).1.2⟩,
    fun x hx => ⟨hx.2,(hs hx.1).2⟩,?_⟩⟩
  exact interior_maximal (show V ⊆ {y | χ y = 1} from he) hV (hzV rfl)

namespace Patch

variable (S : Patch T z Γ)

def inner : Set (Point d) := frontier D.carrier ∩ interior {y | S.χ y = 1}

theorem open_wall : D.IsPatch S.inner :=
  ⟨⟨z,S.wall,S.plateau⟩,_,isOpen_interior,rfl⟩

theorem active (hx : x ∈ S.inner) : S.χ x = 1 := interior_subset hx.2

theorem supported (hx : x ∈ S.inner) : x ∈ tsupport S.χ :=
  subset_tsupport _ (show S.χ x ≠ 0 by rw [S.active hx]; simp)

theorem sub : S.inner ⊆ Γ := fun _ hx => S.subset ⟨S.supported hx,hx.1⟩

theorem valid_all (m : Mode D z) : tsupport S.χ ⊆ patch T (orient m) :=
  fun _ hx => S.toFrame.valid_mode T m (S.inside hx).1

theorem neighborhood : z ∈ interior (tsupport S.χ) :=
  interior_maximal (show interior {x | S.χ x = 1} ⊆ tsupport S.χ from
    fun x hx => subset_tsupport _ (show S.χ x ≠ 0 by
      rw [show S.χ x = 1 from interior_subset hx]; simp)) isOpen_interior S.plateau

end Patch
end NavierStokes.BoundaryDirection
