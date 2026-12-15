module

public import NavierStokes.Potential.Motion
public import NavierStokes.Potential.WallSmooth

/-! # Smooth switches and compact transport windows -/

@[expose] public section

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace NavierStokes.Domain.ReturnMotion

variable {d : ℕ} {D : Domain d} {B C K : Set (Point d)}
  (M : D.ReturnMotion B C K)

/-- The space-time cylinders on which the material data are modified. -/
def windows : Set (SpaceTime d) :=
  ⋃ i, Icc (M.l i) (M.r i) ×ˢ closure (M.O i)

theorem windows_compact : IsCompact M.windows :=
  isCompact_iUnion fun i => isCompact_Icc.prod (M.compact i)

theorem windows_inside : M.windows ⊆ Ioo (0:ℝ) 1 ×ˢ D.carrier := by
  intro p hp
  obtain ⟨i,hi⟩ := mem_iUnion.mp hp
  exact ⟨M.times i hi.1,M.inside i hi.2⟩

def transport (p : SpaceTime d) : SpaceTime d := (p.1,M.X p.1 p.2)

theorem transport_smooth :
    ContDiffOn ℝ ∞ M.transport (univ ×ˢ closure D.carrier) :=
  contDiffOn_fst.prodMk (M.flow.smooth M.generated.wall)

theorem transport_windows_compact : IsCompact (M.transport '' M.windows) :=
  M.windows_compact.image_of_continuousOn (M.transport_smooth.continuousOn.mono
    (fun _ hp => ⟨mem_univ _,subset_closure (M.windows_inside hp).2⟩))

theorem transport_windows_inside : M.transport '' M.windows ⊆ Ioo (0:ℝ) 1 ×ˢ C := by
  rintro _ ⟨⟨t,x⟩,hp,rfl⟩
  obtain ⟨i,hi⟩ := mem_iUnion.mp hp
  exact ⟨M.times i hi.1,(M.rest i t hi.1).2 hi.2⟩

theorem left_time (i : Fin M.n) : 0 < M.l i :=
  (M.times i (left_mem_Icc.mpr (M.nonempty i).le)).1

theorem right_time (i : Fin M.n) : M.r i < 1 :=
  (M.times i (right_mem_Icc.mpr (M.nonempty i).le)).2

def fade (i : Fin M.n) (t : ℝ) :=
  1 - Real.smoothTransition ((t - M.l i)/(M.r i - M.l i))

theorem fade_smooth (i : Fin M.n) : ContDiff ℝ ∞ (M.fade i) :=
  contDiff_const.sub
    (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _))

theorem fade_one (i : Fin M.n) {t : ℝ} (ht : t ≤ M.l i) : M.fade i t = 1 := by
  rw [fade,Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht)
      (sub_nonneg.mpr (M.nonempty i).le)),sub_zero]

theorem fade_zero (i : Fin M.n) {t : ℝ} (ht : M.r i ≤ t) : M.fade i t = 0 := by
  rw [fade,Real.smoothTransition.one_of_one_le
    ((one_le_div (sub_pos.mpr (M.nonempty i))).mpr (sub_le_sub_right ht _)),sub_self]

theorem fade_deriv (i : Fin M.n) {t : ℝ} (ht : t ∉ Icc (M.l i) (M.r i)) :
    deriv (M.fade i) t = 0 := by
  rcases not_and_or.mp ht with h|h
  · have he : M.fade i =ᶠ[𝓝 t] (fun _ => 1) :=
      (eventually_lt_nhds (lt_of_not_ge h)).mono fun _ hu => M.fade_one i hu.le
    rw [he.deriv_eq,deriv_const]
  · have he : M.fade i =ᶠ[𝓝 t] (fun _ => 0) :=
      (eventually_gt_nhds (lt_of_not_ge h)).mono fun _ hu => M.fade_zero i hu.le
    rw [he.deriv_eq,deriv_const]

theorem fade_start : ∀ᶠ t in 𝓝 0, ∀ i, M.fade i t = 1 :=
  eventually_all.mpr fun i => (eventually_lt_nhds (M.left_time i)).mono
    fun _ ht => M.fade_one i ht.le

theorem fade_end : ∀ᶠ t in 𝓝 1, ∀ i, M.fade i t = 0 :=
  eventually_all.mpr fun i => (eventually_gt_nhds (M.right_time i)).mono
    fun _ ht => M.fade_zero i ht.le

end NavierStokes.Domain.ReturnMotion
