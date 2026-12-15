module

public import NavierStokes.Linear.SmoothingCompare
public import NavierStokes.Energy.AlmostEverywhere
public import NavierStokes.Spaces.ConvectionDual
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # The final part of the adjoint test after both controls have switched off -/


@[expose] public section

open Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology NNReal
noncomputable section
namespace NavierStokes.Linear

open Domain Strong Stokes

variable {n : ℕ} {D : Domain n} {hd : n = 2 ∨ n = 3} {G : Background n}
    {a b s h σ m R M L : ℝ} {x : D.VGraph} {f d g e : ℝ → D.Velocity}
    {w u : ℝ → D.VGraph} {F H : NavierStokes.Force n} {K : Set (Point n)}

set_option maxHeartbeats 600000

variable {y : D.VGraph} {v : ℝ → D.VGraph} {l : ℝ → D.Velocity} {c : ℝ}

namespace Smoothing

theorem reflected_integral (hv : Solution D.massInclusion (G.reversed D a s) a s y 0 v l)
    (hB : BoundedDrift (V := D.VGraph) (H := D.Velocity) (G.reversed D a s) a s M)
    (hy : ‖D.massInclusion y‖ = 1) (ha : a ≤ c) (hc : c ≤ s) (hl : s-a ≤ 1) :
    (∫ t, ‖v (reflect a s t)‖ ∂timeMeasure c s) ≤ 1 + Real.exp (M^2) := by
  have hs := ha.trans hc
  have h := hv.mass_integral hs hl hy hB
  have ht := hv.strong.continuous
  have hj := ht.norm.intervalIntegrable_of_Icc (μ := volume) hs
  have hi := (ht.norm.pow 2).intervalIntegrable_of_Icc (μ := volume) hs
  have he := intervalIntegral.integral_mono_on hs hj
    ((intervalIntegrable_const (c := (1:ℝ))).add hi)
    (fun t _ => show ‖v t‖ ≤ 1 + ‖v t‖^2 by nlinarith only [sq_nonneg (‖v t‖-1)])
  rw [intervalIntegral.integral_add intervalIntegrable_const hi,intervalIntegral.integral_const,
    smul_eq_mul,mul_one] at he
  have hu : Integrable (fun t => ‖v (reflect a s t)‖) (timeMeasure a s) :=
    (ht.norm.comp (reflect_continuous a s).continuousOn (fun _ hz => reflect_mem hz)).integrableOn_Icc.mono_set
      Ioo_subset_Icc_self
  refine (integral_mono_measure (timeMeasure_mono ha le_rfl)
    (ae_of_all _ fun t => norm_nonneg _) hu).trans ?_
  change (∫ t in Ioo a s, (fun r => ‖v r‖) (a+s-t)) ≤ _
  rw [← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le hs,
    intervalIntegral.integral_comp_sub_left (f := fun r => ‖v r‖) (a+s),add_sub_cancel_left,add_sub_cancel_right]
  exact he.trans (add_le_add hl h)

def residual (D : Domain n) (hd : n = 2 ∨ n = 3) (a s : ℝ)
    (f g : ℝ → D.Velocity) (w v : ℝ → D.VGraph) (t : ℝ) :=
  ⟪f t - g t,D.massInclusion (v (reflect a s t))⟫ - D.trilinear hd (w t) (w t) (v (reflect a s t))

section Generic
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B : E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ)
theorem tri_cont {z y : ℝ → E} (hz : ContinuousOn z (Icc a s)) (hy : ContinuousOn y (Icc a s)) :
    ContinuousOn (fun t => B (z t) (z t) (y t)) (Icc a s) :=
  ((B.continuous.comp_continuousOn hz).clm_apply hz).clm_apply hy
end Generic

def triNorm (D : Domain n) (hd : n = 2 ∨ n = 3) := (n:ℝ) * ‖D.VEmbedFour hd‖^2
theorem tri_nonneg (D : Domain n) (hd : n = 2 ∨ n = 3) : 0 ≤ triNorm D hd := by
  unfold triNorm
  positivity

theorem tri_le (hd : n = 2 ∨ n = 3) {z : D.VGraph} (hz : ‖z‖ ≤ R) (y : D.VGraph) :
    ‖D.trilinear hd z z y‖ ≤ triNorm D hd * R^2 * ‖y‖ := by
  have hu := ((D.VEmbedFour hd).le_opNorm z).trans
    (mul_le_mul_of_nonneg_left hz (norm_nonneg (D.VEmbedFour hd)))
  refine ((D.trilinear hd z z).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right ((D.trilinear_dual_le hd z z).trans ?_) (norm_nonneg _))
  rw [mul_assoc,← sq,triNorm,mul_assoc,← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hu _) (by positivity)

theorem residual_cont (hd : n = 2 ∨ n = 3) (hf : Continuous f) (hg : Continuous g)
    (hw : ContinuousOn w (Icc a s)) (hv : ContinuousOn v (Icc a s)) :
    ContinuousOn (residual D hd a s f g w v) (Icc a s) := by
  have ht := hv.comp (reflect_continuous a s).continuousOn (fun _ hz => reflect_mem hz)
  exact ((hf.sub hg).continuousOn.inner (𝕜 := ℝ)
    (D.massInclusion.continuous.comp_continuousOn ht)).sub
    (tri_cont (E := D.VGraph) (D.trilinear hd) hw ht)

theorem late (hd : n = 2 ∨ n = 3)
    (hv : Solution D.massInclusion (G.reversed D a s) a s y 0 v l)
    (hB : BoundedDrift (V := D.VGraph) (H := D.Velocity) (G.reversed D a s) a s M)
    (hy : ‖D.massInclusion y‖ = 1) (ha : a ≤ c) (hc : c ≤ s) (hl : s-a ≤ 1)
    (hf : ∀ t ∈ Ioo c s, f t = g t) (hw : ∀ t ∈ Ioo c s, ‖w t‖ ≤ R) :
    (∫ t, residual D hd a s f g w v t ∂timeMeasure c s) ≤
      triNorm D hd * R^2 * (1+Real.exp (M^2)) := by
  have hu : Integrable (fun t => ‖v (reflect a s t)‖) (timeMeasure c s) :=
    (hv.strong.continuous.norm.comp (reflect_continuous a s).continuousOn
      (fun _ hz => reflect_mem hz)).integrableOn_Icc.mono_set
        (Ioo_subset_Icc_self.trans (Icc_subset_Icc ha le_rfl))
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (hu.const_mul (triNorm D hd * R^2)) ?_).trans ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [residual,hf t ht,sub_self,inner_zero_left,zero_sub,norm_neg]
    exact tri_le hd (hw t ht) _
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (reflected_integral hv hB hy ha hc hl)
    (mul_nonneg (tri_nonneg D hd) (sq_nonneg _))

theorem split_test (hd : n = 2 ∨ n = 3) (hf : Continuous f) (hg : Continuous g)
    (hw : ContinuousOn w (Icc a s)) (hv : ContinuousOn v (Icc a s)) (ha : a ≤ c) (hc : c ≤ s) :
    TestResidual D hd a s f g w v =
      (∫ t, residual D hd a s f g w v t ∂timeMeasure a c) +
      (∫ t, residual D hd a s f g w v t ∂timeMeasure c s) := by
  have hi := (residual_cont hd hf hg hw hv).integrableOn_Icc (μ := volume)
  have he := Energy.integral_Ioc_split (hi.mono_set Ioo_subset_Icc_self) ha hc le_rfl
  simp only [integral_Ioc_eq_integral_Ioo] at he
  exact he.symm

theorem switched_off (hF : Continuous F) (hs : ∀ z ∈ tsupport F, z.1 ≤ c)
    {t : ℝ} (ht : c < t) : Pressure.bodySlice D hF t = 0 := by
  apply Lp.ext
  filter_upwards [Pressure.bodySlice_ae D hF t, Lp.coeFn_zero (Point n) 2 D.bulk] with y hy h0
  rw [hy,h0]
  by_contra h
  exact ht.not_ge (hs (t,y) (subset_tsupport _ h))


end Smoothing
end NavierStokes.Linear
