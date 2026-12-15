module

public import NavierStokes.Potential.MotionWindows
import NavierStokes.Spaces.Partition

/-! # Material data for transport of a differential one-form -/

@[expose] public section

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace NavierStokes.Domain.ReturnMotion

variable {d : ℕ} {D : Domain d} {B C K : Set (Point d)}
  (M : D.ReturnMotion B C K)

/-- A change of material data whose entire time derivative is localized
in the rest windows of the return motion. -/
structure Material (w₀ w : Point d → Point d) where
  F : ℝ → Point d → Point d
  S : ℝ → Point d → Point d
  smooth : ContDiffOn ℝ ∞ (Function.uncurry F) (univ ×ˢ closure D.carrier)
  source_smooth : ContDiff ℝ ∞ (Function.uncurry S)
  source_support : tsupport (Function.uncurry S) ⊆ M.windows
  derivative : ∀ t x, HasDerivAt (fun s => F s x) (S t x) t
  initial : ∀ᶠ t in 𝓝 0, F t = w₀
  final : ∀ᶠ t in 𝓝 1, F t = w₀ - w
  outside : ∀ t x, x ∉ K → F t x = w₀ x

theorem material (hK : IsCompact K) {w₀ w : Point d → Point d}
    (h₀ : ContDiffOn ℝ ∞ w₀ (closure D.carrier)) (hw : ContDiff ℝ ∞ w)
    (hs : tsupport w ⊆ K) : Nonempty (M.Material w₀ w) := by
  obtain ⟨s,χ,V,_,hV,hχ,h1⟩ := finite_smooth_partition M.O M.openSet hK M.cover
  let W := fun i x => χ i x • w x
  have hW (i) : ContDiff ℝ ∞ (W i) := (hχ i).1.smul hw
  have hw0 {x : Point d} (hx : x ∉ K) : w x = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => hx (hs h))
  have hsum (x) : ∑ i ∈ s, W i x = w x := by
    dsimp [W]
    rw [← Finset.sum_smul]
    by_cases hx : x ∈ K
    · rw [h1 x (hV hx),one_smul]
    · rw [hw0 hx,smul_zero]
  let F := fun t x => (w₀ x - w x) + ∑ i ∈ s, M.fade i t • W i x
  let S := fun t x => ∑ i ∈ s, deriv (M.fade i) t • W i x
  refine ⟨⟨F,S,?_,?_,?_,?_,?_,?_,?_⟩⟩
  · apply ContDiffOn.add
    · exact (h₀.sub hw.contDiffOn).comp contDiffOn_snd (fun _ hp => hp.2)
    · apply ContDiffOn.sum
      exact fun i _ => (((M.fade_smooth i).comp contDiff_fst).smul
        ((hW i).comp contDiff_snd)).contDiffOn
  · apply ContDiff.sum
    intro i _
    have hd := (show ContDiff ℝ (∞ + 1) (M.fade i) by simpa using M.fade_smooth i).deriv'
    exact (hd.comp contDiff_fst).smul ((hW i).comp contDiff_snd)
  · refine closure_minimal ?_ M.windows_compact.isClosed
    rintro ⟨t,x⟩ hp
    by_contra hn
    apply hp
    apply Finset.sum_eq_zero
    intro i _
    by_cases ht : t ∈ Icc (M.l i) (M.r i)
    · have hx : x ∉ tsupport (χ i) :=
        fun h => hn (mem_iUnion.mpr ⟨i,ht,subset_closure ((hχ i).2.2.1 h)⟩)
      simp [W,image_eq_zero_of_notMem_tsupport hx]
    · simp [M.fade_deriv i ht]
  · intro t x
    exact (HasDerivAt.fun_sum (fun i _ =>
      ((M.fade_smooth i).differentiable (by simp) t).hasDerivAt.smul_const (W i x))).const_add _
  · filter_upwards [M.fade_start] with t ht
    funext x
    simp [F,ht,hsum]
  · filter_upwards [M.fade_end] with t ht
    funext x
    simp [F,ht]
  · intro t x hx
    simp [F,W,hw0 hx]

variable {M} {w₀ w : Point d → Point d} (P : M.Material w₀ w)

theorem Material.source_compact : HasCompactSupport (Function.uncurry P.S) :=
  M.windows_compact.of_isClosed_subset (isClosed_tsupport _) P.source_support

theorem Material.wall (hK : K ⊆ D.carrier) (h₀ : EqOn w₀ 0 (frontier D.carrier))
    (t : ℝ) : EqOn (P.F t) 0 (frontier D.carrier) := by
  intro x hx
  have hx' : x ∉ K := fun h => hx.2 (D.isOpen.interior_eq.symm ▸ hK h)
  exact (P.outside t x hx').trans (h₀ hx)

end NavierStokes.Domain.ReturnMotion
