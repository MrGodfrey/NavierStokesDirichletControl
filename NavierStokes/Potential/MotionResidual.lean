module

public import NavierStokes.Potential.MotionLift
import Mathlib.Tactic.Abel

/-! # Stability of the residual under a small smooth trace lifting -/

@[expose] public section

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace NavierStokes.Domain

variable {d : ℕ} {D : Domain d} {A V : Point d → Point d}
  {U W : ℝ → Point d → Point d} {x : Point d} {k : ℕ} {a b t : ℝ}

theorem SpaceTimeBound.spatial (h : SpaceTimeBound k U t a)
    (D : Domain d) (hu : ContDiff ℝ ∞ (U t)) : D.spatialBound k (U t) a := by
  intro j hj x hx
  rw [iteratedFDerivWithin_eq_iteratedFDeriv D.uniqueDiffOn_closure
    (hu.contDiffAt.of_le (by simp)) hx]
  simpa using h 0 j (by omega) x

theorem SpaceTimeBound.time (h : SpaceTimeBound 2 U t a) (x : Point d) :
    ‖deriv (fun s => U s x) t‖ ≤ a := by
  simpa only [iteratedDeriv_one,norm_iteratedFDeriv_zero] using h 1 0 (by decide) x

theorem spatialBound.mono (h : D.spatialBound k A a) (hab : a ≤ b) : D.spatialBound k A b :=
  fun j hj x hx => (h j hj x hx).trans hab

theorem spatialBound.add (hA : ContDiffOn ℝ ∞ A (closure D.carrier))
    (hV : ContDiffOn ℝ ∞ V (closure D.carrier)) (ha : D.spatialBound k A a)
    (hb : D.spatialBound k V b) : D.spatialBound k (A+V) (a+b) := by
  intro j hj x hx
  rw [iteratedFDerivWithin_add_apply ((hA x hx).of_le (by simp))
    ((hV x hx).of_le (by simp)) D.uniqueDiffOn_closure hx]
  exact (norm_add_le _ _).trans (add_le_add (ha _ hj _ hx) (hb _ hj _ hx))

theorem spatialBound.value (h : D.spatialBound k A a) (hx : x ∈ closure D.carrier) : ‖A x‖ ≤ a := by
  simpa only [norm_iteratedFDerivWithin_zero] using h 0 (Nat.zero_le _) x hx

theorem spatialBound.derivative (h : D.spatialBound 2 A a) (hx : x ∈ D.carrier) :
    ‖fderiv ℝ A x‖ ≤ a := by
  have hi := subset_closure hx
  have he := h 1 (by decide) x hi
  rwa [norm_iteratedFDerivWithin_one _ (D.uniqueDiffOn_closure x hi),
    fderivWithin_of_mem_nhds (mem_of_superset (D.isOpen.mem_nhds hx) subset_closure)] at he

theorem spatialBound.laplace (hA : ContDiffOn ℝ ∞ A (closure D.carrier))
    (h : D.spatialBound 2 A a) (hx : x ∈ closure D.carrier) : ‖D.vectorLaplace A x‖ ≤ d * a := by
  have hu := D.uniqueDiffOn_closure
  have hd := hA.fderivWithin hu (m := ∞) (by simp)
  unfold vectorLaplace
  refine (norm_sum_le _ _).trans ?_
  have hs : (∑ _ : Fin d, a) = d * a := by simp
  rw [← hs]
  apply Finset.sum_le_sum
  intro i _
  have hb := norm_iteratedFDerivWithin_clm_apply_const (c := axis i)
    (n := 1) (hd x hx) hu hx (by simp)
  rw [norm_iteratedFDerivWithin_one _ (hu x hx),axis_norm,one_mul,
    norm_iteratedFDerivWithin_fderivWithin hu hx] at hb
  refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
  rw [axis_norm,mul_one]
  exact hb.trans (h 2 le_rfl x hx)

theorem pointNS_add (hU : ContDiffOn ℝ ∞ (Function.uncurry U) (univ ×ˢ closure D.carrier))
    (hW : ContDiff ℝ ∞ (Function.uncurry W)) (p : ℝ → Point d → ℝ)
    (t : ℝ) (hx : x ∈ D.carrier) :
    D.pointNS (U+W) p t x - D.pointNS U p t x =
      deriv (fun s => W s x) t - D.vectorLaplace (W t) x +
        fderiv ℝ (U t) x (W t x) + fderiv ℝ (W t) x (U t x) + fderiv ℝ (W t) x (W t x) := by
  have hu : ContDiffOn ℝ ∞ (U t) (closure D.carrier) :=
    hU.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ hx => ⟨mem_univ _,hx⟩
  have hw : ContDiff ℝ ∞ (W t) := hW.comp (contDiff_const.prodMk contDiff_id)
  have hl := D.vectorLaplace_smul_add hu hw.contDiffOn (subset_closure hx) 1
  rw [one_smul,one_smul] at hl
  have ht := ReturnMotion.time_partial ((ReturnMotion.smooth_at hU t hx).differentiableAt (by simp))
  have ht' := ReturnMotion.time_partial (G := W) (hW.differentiable (by simp) (t,x))
  simp only [pointNS,Pi.add_apply,hl,fderiv_add (closure_diff_at hu hx)
    (hw.differentiable (by simp) x),add_apply,map_add]
  rw [(ht.fun_add ht').deriv,ht.deriv,ht'.deriv]
  abel

theorem pointNS_add_bound (hU : ContDiffOn ℝ ∞ (Function.uncurry U) (univ ×ˢ closure D.carrier))
    (hW : ContDiff ℝ ∞ (Function.uncurry W)) (p : ℝ → Point d → ℝ)
    (ha : D.spatialBound 2 (U t) a) (hb : SpaceTimeBound 2 W t b) (hx : x ∈ D.carrier) :
    ‖D.pointNS (U+W) p t x - D.pointNS U p t x‖ ≤ b + d*b + a*b + b*a + b*b := by
  have hw : ContDiff ℝ ∞ (W t) := hW.comp (contDiff_const.prodMk contDiff_id)
  have h := hb.spatial D hw
  have hy := subset_closure hx
  have hmul {L : Point d →L[ℝ] Point d} {v : Point d} {r s : ℝ}
      (hl : ‖L‖ ≤ r) (hv : ‖v‖ ≤ s) : ‖L v‖ ≤ r * s :=
    (L.le_opNorm v).trans (mul_le_mul hl hv (norm_nonneg _) ((norm_nonneg _).trans hl))
  rw [pointNS_add hU hW p t hx]
  refine (norm_add_le _ _).trans (add_le_add ?_ (hmul (h.derivative hx) (h.value hy)))
  refine (norm_add_le _ _).trans (add_le_add ?_ (hmul (h.derivative hx) (ha.value hy)))
  refine (norm_add_le _ _).trans (add_le_add ?_ (hmul (ha.derivative hx) (h.value hy)))
  exact (norm_sub_le _ _).trans (add_le_add (hb.time x) (h.laplace hw.contDiffOn hy))

end NavierStokes.Domain
