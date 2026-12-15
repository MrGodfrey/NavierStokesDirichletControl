module

public import NavierStokes.NormalOuter.Rate
public import NavierStokes.Spaces.VParts
public import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Tactic.Ring

/-! # A moving half-period integral for smooth fields -/

@[expose] public section
noncomputable section

open Set Filter
open scoped ContDiff Topology RealInnerProductSpace

namespace NavierStokes.NormalOuter

open Domain NormalWave Linear

variable {d : ℕ} {D : Domain d} {J : Set ℝ} {k : ℕ} {B M δ : ℝ}
  {U V : SpaceTime d → Point d} {A L W H : ℝ → SpaceTime d → Point d}
  {πA πL πW q : ℝ → SpaceTime d → ℝ}

open MeasureTheory

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : SpaceTime d → E} {r : ℝ}

def window (r : ℝ) (f : SpaceTime d → E) (z : SpaceTime d) :=
  ∫ u in (0:ℝ)..r, f (z.1+u,z.2)

theorem window_smooth (hf : ContDiff ℝ ∞ f) (hr : 0 ≤ r) :
    ContDiff ℝ ∞ (window r f) := by
  let g := fun z : SpaceTime d => fun u => f (z.1+u,z.2)
  have hs : ContDiff ℝ ∞ g.uncurry := hf.comp
    (((contDiff_fst.comp contDiff_fst).add contDiff_snd).prodMk (contDiff_snd.comp contDiff_fst))
  have he : window r f = fun z => ∫ u in Ioc 0 r, g z u := funext fun _ =>
    intervalIntegral.integral_of_le hr
  rw [he]
  exact ContDiff.parametric_integral (n := ⊤) isCompact_Icc Ioc_subset_Icc_self
    measure_Ioc_lt_top.ne hs

theorem window_bound {x : Point d} (h : ∀ t, ‖f (t,x)‖ ≤ M) (hr : 0 ≤ r) (t : ℝ) :
    ‖window r f (t,x)‖ ≤ M*r := by
  apply (intervalIntegral.norm_integral_le_of_norm_le_const (fun u _ => h (t+u))
    (a := 0) (b := r)).trans_eq
  rw [sub_zero,abs_of_nonneg hr]

theorem window_rate [CompleteSpace E] (hf : Continuous f) (r t : ℝ) (x : Point d) :
    HasDerivAt (fun s => window r f (s,x)) (f (t+r,x) - f (t,x)) t := by
  let g := fun s => f (s,x)
  let F := fun s => ∫ u in (0:ℝ)..s, g u
  have hg : Continuous g := hf.comp (continuous_id.prodMk continuous_const)
  have hd (s) : HasDerivAt F (g s) s := intervalIntegral.integral_hasDerivAt_right
    (hg.intervalIntegrable _ _) hg.stronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt
  have he : (fun s => window r f (s,x)) = (fun s => F (s+r) - F s) := by
    funext s
    change (∫ u in (0:ℝ)..r, g (s+u)) = _
    rw [intervalIntegral.integral_comp_add_left,add_zero,eq_sub_iff_add_eq,add_comm]
    exact intervalIntegral.integral_add_adjacent_intervals (hg.intervalIntegrable _ _)
      (hg.intervalIntegrable _ _)
  rw [he]
  have hh := (hd (t+r)).scomp t ((hasDerivAt_id' t).add_const r)
  rw [one_smul] at hh
  exact hh.sub (hd t)

def matrix (U : SpaceTime d → Point d) (z : SpaceTime d) : SpatialEnd d :=
  (fderiv ℝ U z).comp (ContinuousLinearMap.inr ℝ ℝ (Point d))

theorem matrix_smooth (hU : ContDiff ℝ ∞ U) : ContDiff ℝ ∞ (matrix U) :=
  (hU.fderiv_right (by simp)).clm_comp contDiff_const

theorem matrix_at (hU : ContDiff ℝ ∞ U) (t : ℝ) (x : Point d) :
    matrix U (t,x) = fderiv ℝ (sectionAt U t) x :=
  ContinuousLinearMap.ext fun v => (space_at hU t x v).symm

theorem matrix_time (hU : ContDiff ℝ ∞ U) (h : OnClosure D (k+2) U M)
    (s t : ℝ) {x : Point d} (hx : x ∈ closure D.carrier) :
    ‖matrix U (t,x) - matrix U (s,x)‖ ≤ M * ‖t-s‖ := by
  let f := fun r => fderiv ℝ U (r,x)
  have hd (r) : HasDerivAt f (fderiv ℝ (fderiv ℝ U) (r,x) (1,0)) r :=
    ReturnMotion.time_partial (G := sectionAt (fderiv ℝ U))
      ((hU.fderiv_right (by simp : ∞+1 ≤ ∞)).differentiable (by simp) (r,x))
  have hb (r) : ‖deriv f r‖ ≤ M := by
    rw [(hd r).deriv]
    apply ((fderiv ℝ (fderiv ℝ U) (r,x)).le_opNorm _).trans
    rw [show ‖((1:ℝ),(0:Point d))‖ = 1 by simp [Prod.norm_def],mul_one]
    exact (jet_diff (jet_diff (h (r,x) hx))).base
  have he := (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
    (fun r _ => (hd r).differentiableAt) (fun r _ => hb r) (mem_univ s) (mem_univ t)
  let i := ContinuousLinearMap.inr ℝ ℝ (Point d)
  have hi : ‖i‖ ≤ 1 := i.opNorm_le_bound zero_le_one fun w => by simp [i,Prod.norm_def]
  change ‖(f t - f s).comp i‖ ≤ _
  exact ((f t - f s).opNorm_comp_le i).trans ((mul_le_of_le_one_right (norm_nonneg _) hi).trans he)

end NavierStokes.NormalOuter
