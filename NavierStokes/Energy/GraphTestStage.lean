module

public import NavierStokes.Energy.GraphTestProjection
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Testing a finite Galerkin solution with a smooth graph path

The projected test has compact time support. Integration of the product
rule moves the time derivative onto the test. Orthogonality removes the
projection in both linear terms.
-/

@[expose] public section

open Set Filter MeasureTheory
open scoped Topology RealInnerProductSpace ContDiff

noncomputable section

namespace NavierStokes

namespace Energy

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  {a b : ℝ} {u v : ℝ → X}

theorem ac_inner_paths (hu : AbsolutelyContinuousOnInterval u a b)
    (hv : AbsolutelyContinuousOnInterval v a b) :
    AbsolutelyContinuousOnInterval (fun t => ⟪u t, v t⟫) a b := by
  have hsq {w : ℝ → X} (hw : AbsolutelyContinuousOnInterval w a b) :
      AbsolutelyContinuousOnInterval (fun t => ‖w t‖ ^ 2) a b := by
    have hn := lipschitzWith_one_norm.comp_absolutelyContinuousOnInterval hw
    simpa only [sq, Function.comp_def, Pi.mul_def] using hn.mul hn
  have he : (fun t => ⟪u t, v t⟫) =
      (fun t => (1 / 2 : ℝ) * (‖u t‖ ^ 2 + ‖v t‖ ^ 2 - ‖(u - v) t‖ ^ 2)) := by
    funext t
    rw [Pi.sub_apply, norm_sub_sq_real]
    ring
  rw [he]
  exact (((hsq hu).add (hsq hv)).sub (hsq (hu.sub hv))).const_mul _

theorem test_by_parts (hab : a ≤ b) (hu : AbsolutelyContinuousOnInterval u a b)
    (hdu : ∀ᵐ t, t ∈ Icc a b → HasDerivAt u (deriv u t) t)
    (hv : ContDiff ℝ 1 v) (ha : v a = 0) (hb : v b = 0)
    {v' : ℝ → X} (hdv : ∀ t, HasDerivAt v (v' t) t)
    {rhs : ℝ → ℝ} (he : ∀ᵐ t, t ∈ Icc a b →
      HasDerivAt (fun r => ⟪v t, u r⟫) (rhs t) t) :
    (∫ t, ⟪v' t, u t⟫ + rhs t ∂timeMeasure a b) = 0 := by
  have hac := ac_inner_paths hv.contDiffOn.absolutelyContinuousOnInterval hu
  have h := hac.integral_deriv_eq_sub
  have hd : ∀ᵐ t, t ∈ uIoc a b → deriv (fun r => ⟪v r, u r⟫) t = ⟪v' t, u t⟫ + rhs t := by
    filter_upwards [hdu, he] with t ht ht' hm
    have hm' : t ∈ Icc a b := by rw [uIoc_of_le hab] at hm; exact Ioc_subset_Icc_self hm
    have hx := (hasDerivAt_const t (v t)).inner ℝ (ht hm')
    rw [inner_zero_left, add_zero] at hx
    rw [← hx.unique (ht' hm'), add_comm]
    exact ((hdv t).inner ℝ (ht hm')).deriv
  rw [intervalIntegral.integral_congr_ae hd, intervalIntegral.integral_of_le hab,
    ha, hb, inner_zero_left, inner_zero_left, sub_zero] at h
  rw [show timeMeasure a b = volume.restrict (Ioc a b) from
    Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  exact h

end Energy

namespace Domain

variable {d : ℕ} (D : Domain d) {a b : ℝ} {g : ℝ → D.VDual} {y : D.Velocity}
  {hd : d = 2 ∨ d = 3} {n : ℕ} {q : ℝ → D.trial n}

theorem free_test_projected (hab : a ≤ b) (hq : D.SolvesFree hd 1 g a b y n q)
    {φ : ℝ → D.VGraph} (hφ : ContDiff ℝ ∞ φ) (hs : tsupport φ ⊆ Ioo a b) :
    (∫ t, ⟪D.VEmbed (deriv φ t), D.VEmbed (D.trialLift n (q t))⟫ +
      (-1 * ⟪(φ t).val.snd, (D.trialLift n (q t)).val.snd⟫ -
       D.trilinear hd (D.trialLift n (q t)) (D.trialLift n (q t)) (D.graphProjection n (φ t)) +
       g t (D.graphProjection n (φ t))) ∂timeMeasure a b) = 0 := by
  have hp : ContDiff ℝ 1 (fun t => D.testProjection n (φ t)) :=
    (D.testProjection n).contDiff.comp (hφ.of_le (by simp))
  have ha : φ a = 0 := image_eq_zero_of_notMem_tsupport fun h => (lt_irrefl a) (hs h).1
  have hb : φ b = 0 := image_eq_zero_of_notMem_tsupport fun h => (lt_irrefl b) (hs h).2
  let R := fun t => -1 * ⟪(φ t).val.snd, (D.trialLift n (q t)).val.snd⟫ -
       D.trilinear hd (D.trialLift n (q t)) (D.trialLift n (q t)) (D.graphProjection n (φ t)) +
       g t (D.graphProjection n (φ t))
  have hr : ∀ᵐ t, t ∈ Icc a b →
      HasDerivAt (fun r => ⟪D.testProjection n (φ t), q r⟫) (R t) t := by
    filter_upwards [hq.test] with t ht hm
    unfold R
    rw [← D.graphProjection_viscosity n (φ t) (q t)]
    exact ht hm (D.testProjection n (φ t))
  have h := Energy.test_by_parts hab hq.ac hq.diff hp (by rw [ha, map_zero])
    (by rw [hb, map_zero]) (D.testProjection_deriv hφ n) hr
  simp only [D.testProjection_pair] at h
  simp only [D.trialLift_image]
  exact h

end Domain
end NavierStokes
