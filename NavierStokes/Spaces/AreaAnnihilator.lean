module

public import NavierStokes.Spaces.AreaGreen
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-!
# Normal trace characterization of H

The test functions here are smooth in the ambient space. Thus the
distribution lemma on the surface measure works without a chart.
-/

@[expose] public section

namespace NavierStokes.Domain.Gauss

noncomputable section

open Set Filter MeasureTheory
open scoped RealInnerProductSpace ContDiff

variable {d : ℕ} (D : Domain d)

theorem solenoidal_iff (u : D.Velocity) (W : Set (Point d)) :
    u ∈ D.solenoidal W ↔ ∀ φ : Point d → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ W → (∫ x, ⟪gradient φ x,u x⟫ ∂D.bulk) = 0 := by
  constructor
  · intro hu φ hφ hc hs
    have hcont : Continuous (gradient φ) :=
      (InnerProductSpace.toDual ℝ (Point d)).symm.continuous.comp
        (hφ.continuous_fderiv (by simp))
    have hm := D.continuous_mem_bulk hcont
    have ht : hm.toLp _ ∈ D.testGradients W := ⟨φ,hφ,hc,hs,hm.coeFn_toLp⟩
    have he := (Submodule.mem_orthogonal _ _).mp hu _ (Submodule.subset_span ht)
    rw [L2.inner_def] at he
    refine (integral_congr_ae ?_).trans he
    filter_upwards [hm.coeFn_toLp] with x hx
    rw [hx]
  · intro h
    apply (Submodule.mem_orthogonal _ _).mpr
    intro g hg
    induction hg using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨φ,hφ,hc,hs,he⟩ := hg
      rw [L2.inner_def]
      refine (integral_congr_ae ?_).trans (h φ hφ hc hs)
      filter_upwards [he] with x hx
      rw [hx]
    | zero => rw [inner_zero_left]
    | add x y _ _ hx hy => rw [inner_add_left,hx,hy,add_zero]
    | smul c x _ hx => rw [real_inner_smul_left,hx,mul_zero]

variable [NeZero d]

theorem mem_H_iff (law : DirectionLaw D) {u : D.Velocity} {h : D.Wall (Point d)}
    (ht : D.HasTrace u h) :
    u ∈ D.H ↔ D.DivFree u ∧ D.componentWall h = 0 := by
  constructor
  · intro hu
    have hd := D.divFree_of_mem_H hu
    refine ⟨hd,Lp.ext ?_⟩
    refine EventuallyEq.trans ?_ (Lp.coeFn_zero ℝ 2 D.surface).symm
    apply ae_eq_zero_of_integral_contDiff_smul_eq_zero
      ((Lp.memLp _).integrable (by norm_num)).locallyIntegrable
    intro φ hφ hc
    have he := green_divFree D law hφ ht hd
    rw [(solenoidal_iff D u univ).mp hu φ hφ hc (subset_univ _),mul_zero] at he
    refine (integral_congr_ae ?_).trans he
    filter_upwards [D.componentWall_ae h] with x hx
    rw [hx,real_inner_comm,smul_eq_mul]
  · rintro ⟨hd,hz⟩
    apply (solenoidal_iff D u univ).mpr
    intro φ hφ _ _
    have he := green_divFree D law hφ ht hd
    apply (mul_eq_zero.mp (he.symm.trans ?_)).resolve_left
      (NNReal.coe_ne_zero.mpr (Area.surfaceScale_pos d).ne')
    apply integral_eq_zero_of_ae
    filter_upwards [D.componentWall_ae h,Lp.coeFn_zero ℝ 2 D.surface] with x hx h0
    rw [real_inner_comm,← hx,hz,h0,Pi.zero_apply,mul_zero]

theorem normal_mem_H_iff (law : DirectionLaw D) {u : D.Velocity} {a : D.Wall ℝ}
    (ht : D.HasTrace u (D.normalWall a)) (hd : D.DivFree u) :
    u ∈ D.H ↔ a = 0 := by
  simp [mem_H_iff D law ht,hd]

end
end NavierStokes.Domain.Gauss
