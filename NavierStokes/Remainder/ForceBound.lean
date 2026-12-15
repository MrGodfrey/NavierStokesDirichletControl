module

public import NavierStokes.Remainder.Rapid
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Distance-weighted residuals in the dual of the Dirichlet graph -/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ContDiff RealInnerProductSpace
noncomputable section

namespace NavierStokes.Remainder

open Domain Strong Linear

variable {d : ℕ} {D : Domain d} {G : Background d} {a b s t δ C H M : ℝ}
    {v : D.VGraph} {W : Point d → Point d} {hd : d = 2 ∨ d = 3}
    {N : D.VGraph →L[ℝ] D.Velocity →L[ℝ] D.Velocity}


open Pressure

theorem force_bound [NeZero d] (hh : D.Hardy H)
    {L : NavierStokes.Force d} (hr : Continuous L)
    (hb : lpNorm (fun x => D.wallDist x • L (t,x)) 2 D.bulk ≤ C) (v : D.VGraph) :
    |⟪bodySlice D hr t,D.VEmbed v⟫| ≤ C * (H * ‖v‖) := by
  obtain ⟨r,h₁,h₂⟩ := hh v
  let F := fun x => D.wallDist x • L (t,x)
  have hc : Continuous F := D.continuous_wallDist.smul (hr.comp (continuous_const.prodMk continuous_id))
  have hf := D.continuous_mem_bulk hc
  let q := hf.norm.toLp _
  have hq : ‖q‖ ≤ C := by
    unfold q
    rw [Lp.norm_toLp,eLpNorm_norm F hf.aestronglyMeasurable]
    exact hb
  have he : |⟪bodySlice D hr t,D.VEmbed v⟫| ≤ ⟪q,r⟫ := by
    rw [L2.inner_def,L2.inner_def]
    refine abs_integral_le_integral_abs.trans (integral_mono_ae
      (L2.integrable_inner (𝕜 := ℝ) _ _).abs (L2.integrable_inner _ _) ?_)
    filter_upwards [bodySlice_ae D hr t,h₂,hf.norm.coeFn_toLp,
      ae_restrict_mem D.isOpen.measurableSet] with x hx hy hz hm
    refine (abs_real_inner_le_norm _ _).trans ?_
    have he : q x = ‖D.wallDist x • L (t,x)‖ := hz
    rw [Real.inner_apply,he,norm_smul,Real.norm_of_nonneg (wallDist_pos hm).le,hx,hy.2]
    exact le_of_eq (by ring)
  exact he.trans ((real_inner_le_norm _ _).trans
    (mul_le_mul hq h₁ (norm_nonneg _) ((norm_nonneg _).trans hq)))

end NavierStokes.Remainder
