module

public import NavierStokes.Stress.BoxSupport
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Commutation of distinct coordinate projections

Fubini is applied to the compact rectangle spanned by the two coordinates.
The other space and time variables are held fixed throughout.
-/

@[expose] public section

namespace NavierStokes.Stress

noncomputable section

open Set MeasureTheory Smooth

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace BoxAxis

variable (p q : BoxAxis E) (w z : BoxWindow)

theorem replace_comm (hp : p.coord q.vec = 0) (hq : q.coord p.vec = 0)
    (x : E) (s t : ℝ) :
    q.replace (p.replace x s) t = p.replace (q.replace x t) s := by
  change p.replace x s + (t - q.coord (p.replace x s)) • q.vec =
    q.replace x t + (s - p.coord (q.replace x t)) • p.vec
  rw [p.transverse _ hq, q.transverse _ hp]
  exact add_right_comm _ _ _

theorem mass_comm (hp : p.coord q.vec = 0) (hq : q.coord p.vec = 0) (f : Smooth E) :
    p.mass w.lo w.hi (q.mass z.lo z.hi f) = q.mass z.lo z.hi (p.mass w.lo w.hi f) := by
  apply Smooth.ext
  intro x
  let F := fun s t => ev (q.replace (p.replace x s) t) f
  have hc : Continuous (Function.uncurry F) := by
    change Continuous (fun y : ℝ × ℝ => f.val (q.replace (p.replace x y.1) y.2))
    have hf := (regular f).continuous
    unfold replace
    fun_prop
  have hi : Integrable (Function.uncurry F)
      ((volume.restrict (Ioc w.lo w.hi)).prod (volume.restrict (Ioc z.lo z.hi))) := by
    rw [Measure.prod_restrict]
    exact (hc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  simp only [ev_mass, intervalIntegral.integral_of_le w.lt.le, intervalIntegral.integral_of_le z.lt.le,
    ← p.replace_comm q hp hq]
  exact integral_integral_swap hi

theorem mass_P_transverse (hq : q.coord p.vec = 0) (f : Smooth E) :
    p.mass w.lo w.hi (q.P z f) =
      q.bump z * p.mass w.lo w.hi (q.mass z.lo z.hi f) := by
  apply Smooth.ext
  intro x
  simp only [ev_mass, ev_P, p.transverse _ hq, map_mul, ev_bump, intervalIntegral.integral_const_mul]

theorem P_comm (hp : p.coord q.vec = 0) (hq : q.coord p.vec = 0) (f : Smooth E) :
    p.P w (q.P z f) = q.P z (p.P w f) := by
  rw [p.P_apply, q.P_apply z (p.P w f), p.mass_P_transverse q w z hq,
    q.mass_P_transverse p z w hp, p.mass_comm q w z hp hq, mul_left_comm]

end BoxAxis

namespace Axes

variable {I : Type*} [DecidableEq I] (a : Axes E I) (w : I → BoxWindow)

theorem P_comm (i j : I) (f : Smooth E) :
    (a.axis i).P (w i) ((a.axis j).P (w j) f) =
      (a.axis j).P (w j) ((a.axis i).P (w i) f) := by
  by_cases hij : i = j
  · subst j
    rfl
  apply BoxAxis.P_comm
  · change a.coord i (a.vec j) = 0
    simp [a.dual, Ne.symm hij]
  · change a.coord j (a.vec i) = 0
    simp [a.dual, hij]

end Axes
end
end NavierStokes.Stress
