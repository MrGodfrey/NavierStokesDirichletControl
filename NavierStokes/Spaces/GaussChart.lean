module

public import NavierStokes.Spaces.GaussLines
public import NavierStokes.Spaces.Flatten
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Linarith

/-!
# Directional charts for a regular wall

The direction need only have positive pairing with the normal. This
allows the use of several independent slicing directions at each point.
-/

@[expose] public section

open MeasureTheory Set Filter Submodule InnerProductSpace
open scoped RealInnerProductSpace ContDiff Topology

noncomputable section

namespace NavierStokes.Domain.Gauss

variable {d : ℕ} {n x : Point d} {D : Domain d} {ρ : Point d → ℝ}

def flatten (n : Point d) (ρ : Point d → ℝ) (y : Point d) :=
  line (proj n y) (ρ y)

theorem flatten_smooth (n : Point d) (hs : ContDiffAt ℝ ∞ ρ x) :
    ContDiffAt ℝ ∞ (flatten n ρ) x :=
  (((Plane n).subtypeL.comp (proj n)).contDiff.contDiffAt).add (hs.smul contDiffAt_const)

theorem flatten_deriv (n : Point d) (hs : ContDiffAt ℝ ∞ ρ x) (v : Point d) :
    fderiv ℝ (flatten n ρ) x v = line (proj n v) (fderiv ℝ ρ x v) := by
  let P := (Plane n).subtypeL.comp (proj n)
  have h := P.hasFDerivAt.add ((hs.differentiableAt (by simp)).hasFDerivAt.smul_const n)
  exact congrArg (fun L : Point d →L[ℝ] Point d => L v) h.fderiv

theorem flatten_invertible (hn : ‖n‖ = 1) (hs : ContDiffAt ℝ ∞ ρ x)
    (hp : 0 < fderiv ℝ ρ x n) :
    (fderiv ℝ (flatten n ρ) x).IsInvertible := by
  let A := fderiv ℝ (flatten n ρ) x
  have hi : Function.Injective A.toLinearMap := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    change fderiv ℝ (flatten n ρ) x v = 0 at hv
    rw [flatten_deriv n hs] at hv
    have h₁ := congrArg (proj n) hv
    rw [proj_line hn,map_zero] at h₁
    have h₂ := congrArg (fun y => ⟪n,y⟫) hv
    rw [height_line hn,inner_zero_right] at h₂
    have h₃ := split hn v
    rw [h₁,line,Submodule.coe_zero,zero_add] at h₃
    have he := congrArg (fderiv ℝ ρ x) h₃
    rw [map_smul,h₂,smul_eq_mul] at he
    rw [(mul_eq_zero.mp he).resolve_right hp.ne',zero_smul] at h₃
    exact h₃.symm
  exact ⟨(LinearEquiv.ofInjectiveEndo A.toLinearMap hi).toContinuousLinearEquiv,rfl⟩

theorem flatten_homeomorph (hn : ‖n‖ = 1) (hs : ContDiffAt ℝ ∞ ρ x)
    (hp : 0 < fderiv ℝ ρ x n) :
    ∃ e : OpenPartialHomeomorph (Point d) (Point d), ⇑e = flatten n ρ ∧ x ∈ e.source ∧
      ∀ z ∈ e.target, ContDiffAt ℝ ∞ ρ (e.symm z) →
        0 < fderiv ℝ ρ (e.symm z) n → ContDiffAt ℝ ∞ e.symm z := by
  obtain ⟨A,hA⟩ := flatten_invertible hn hs hp
  have hd : HasFDerivAt (flatten n ρ) (A : Point d →L[ℝ] Point d) x := by
    rw [hA]
    exact ((flatten_smooth n hs).differentiableAt (by simp)).hasFDerivAt
  let e := (flatten_smooth n hs).toOpenPartialHomeomorph _ hd (by simp)
  refine ⟨e,rfl,(flatten_smooth n hs).mem_toOpenPartialHomeomorph_source hd (by simp),?_⟩
  intro z hz h h'
  obtain ⟨B,hB⟩ := flatten_invertible hn h h'
  have hder : HasFDerivAt e (B : Point d →L[ℝ] Point d) (e.symm z) := by
    rw [hB]
    exact ((flatten_smooth n h).differentiableAt (by simp)).hasFDerivAt
  exact e.contDiffAt_symm hz hder (flatten_smooth n h)

theorem compare_height (hn : ‖n‖ = 1) (hs : ContDiffAt ℝ ∞ ρ x)
    (hp : 0 < fderiv ℝ ρ x n) :
    ∃ V : Set (Point d), IsOpen V ∧ x ∈ V ∧ ∀ y ∈ V, ∀ z ∈ V,
      proj n y = proj n z → (ρ y < ρ z ↔ ⟪n,y⟫ < ⟪n,z⟫) := by
  have hF := hs.hasStrictFDerivAt_fderiv (by simp)
  obtain ⟨A,B,hA,ha,hB,hb,H⟩ := mem_nhds_prod_iff'.mp (hF.isLittleO.bound (half_pos hp))
  let V := A ∩ B
  have hm (y) (hy : y ∈ V) (z) (hz : z ∈ V) (he : proj n y = proj n z)
      (h : ⟪n,y⟫ ≤ ⟪n,z⟫) :
      ρ y + (⟪n,z⟫ - ⟪n,y⟫) * (fderiv ℝ ρ x n / 2) ≤ ρ z := by
    have he' : z-y = (⟪n,z⟫-⟪n,y⟫) • n := by
      have hd := split hn (z-y)
      rw [line,map_sub,he,sub_self,Submodule.coe_zero,zero_add,inner_sub_right] at hd
      exact hd.symm
    have hh : ‖ρ z - ρ y - fderiv ℝ ρ x (z-y)‖ ≤ fderiv ℝ ρ x n / 2 * ‖z-y‖ :=
      H (show (z,y) ∈ A ×ˢ B from ⟨hz.1,hy.2⟩)
    rw [he',norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr h),hn,mul_one,map_smul,
      smul_eq_mul,Real.norm_eq_abs] at hh
    linarith only [(abs_le.mp hh).1]
  refine ⟨V,hA.inter hB,⟨ha,hb⟩,?_⟩
  intro y hy z hz he
  constructor
  · intro h
    by_contra! hn'
    exact h.not_ge ((le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hn')
      (half_pos hp).le)).trans (hm z hz y hy he.symm hn'))
  · intro h
    exact lt_of_lt_of_le (lt_add_of_pos_right _
      (mul_pos (sub_pos.mpr h) (half_pos hp))) (hm y hy z hz he h.le)

end NavierStokes.Domain.Gauss
