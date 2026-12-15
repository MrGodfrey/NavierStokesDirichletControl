module

public import NavierStokes.Linear.SmoothingInterior
public import NavierStokes.Strong.Terminal
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # Testing the nonlinear response relative to a smooth linear control -/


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

variable {q : Strong.Force D.Velocity a b}

theorem test_difference (hp : Perturbation hd (G.forward D) a b x f w d q m)
    (hs : s ∈ Icc a b) (k : Solution D.massInclusion (G.forward D) a b x g u e)
    {y : D.VGraph} {v : ℝ → D.VGraph} {l : ℝ → D.Velocity}
    (hv : Solution D.massInclusion (G.reversed D a s) a s y 0 v l) :
    ⟪D.massInclusion (w s - u s),D.massInclusion y⟫ = TestResidual D hd a s f g w v := by
  have : NeZero n := ⟨by omega⟩
  have hr := hp.equation.restrict le_rfl hs.1 hs.2
  have hk := k.restrict le_rfl hs.1 hs.2
  rw [hp.equation.strong.initial] at hr
  rw [k.strong.initial] at hk
  have ht := (G.dual D a s).pairing hs.1 (hr.sub hk) hv
  rw [sub_self,map_zero,inner_zero_left,zero_add,Pi.sub_apply] at ht
  refine ht.trans (integral_congr_ae ?_)
  filter_upwards [ae_mono (timeMeasure_mono le_rfl hs.2) hp.quadratic] with t ht'
  simp only [Pi.sub_apply,inner_sub_left]
  change ⟪f t,D.VEmbed _⟫ - ⟪q t,D.VEmbed _⟫ - ⟪g t,D.VEmbed _⟫ = _
  rw [real_inner_comm (D.VEmbed (v (reflect a s t))) (q t),ht',sub_right_comm]

theorem difference_bound (hp : Perturbation hd (G.forward D) a b x f w d q m)
    (hs : s ∈ Icc a b) (k : Solution D.massInclusion (G.forward D) a b x g u e)
    (hL : 0 ≤ L) (ht : Tests D hd G a s f g w L) :
    ‖D.massInclusion (w s - u s)‖ ≤ L := by
  by_cases hz : D.massInclusion (w s - u s) = 0
  · rwa [hz,norm_zero]
  let y := ‖D.massInclusion (w s - u s)‖⁻¹ • (w s - u s)
  have hn := norm_pos_iff.mpr hz
  have hy : ‖D.massInclusion y‖ = 1 := by
    unfold y
    rw [map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hn),inv_mul_cancel₀ hn.ne']
  obtain ⟨v,p,hv⟩ := Linear.solve (i := D.massInclusion) D.massInclusion_compact
    D.massInclusion_injective (G.reversed_smooth D a s).continuous.continuousOn
    (show MemLp (0 : ℝ → D.Velocity) 2 (timeMeasure a s) from MemLp.zero) hs.1 y
  have hh := (test_difference hp hs k hv).trans_le (ht y v p hy hv)
  unfold y at hh
  rwa [map_smul,real_inner_smul_right,real_inner_self_eq_norm_sq,sq,
    ← mul_assoc,inv_mul_cancel₀ hn.ne',one_mul] at hh

variable [NeZero n]

open Pressure

theorem SmoothControl.terminal (k : SmoothControl D G K a h x σ R F u e)
    {Q : Strong.Force D.Velocity a (a+h)}
    (hp : Perturbation hd (G.forward D) a (a+h) x f w d Q m)
    (hg : Propagates w f a (a+h))
    (hh : 0 < h) (hB : BoundedDrift (V := D.VGraph) (H := D.Velocity) (G.forward D) a (a+h) M)
    (hf : ∀ᵐ t ∂timeMeasure (a+7*h/8) (a+h), f t = 0)
    (hL : 0 ≤ L)
    (ht : Tests D hd G a (a+7*h/8) f (bodySlice D k.smooth.continuous) w L) :
    ‖w (a+h)‖ ≤ 4 * Real.exp (M^2*(h/8)/2) * (L+R*σ) / Real.sqrt (h/8) := by
  let t := a+7*h/8
  have ha : a ≤ t := by unfold t; linarith
  have hb : t < a+h := by unfold t; linarith
  have hs : t ∈ Icc (a+3*h/4) (a+h) := ⟨by unfold t; linarith,hb.le⟩
  have he := difference_bound hp ⟨ha,hb.le⟩ k.solve hL ht
  rw [map_sub] at he
  have hn : ‖D.massInclusion (w t)‖ ≤ L+R*σ :=
    (norm_le_norm_sub_add _ (D.massInclusion (u t))).trans (add_le_add he (k.last t hs))
  have hu := hp.smoothing hg ha hb le_rfl (hB.restrict ha le_rfl) hf
  rw [show a+h-t = h/8 by unfold t; ring] at hu
  exact hu.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hn (by positivity))
    (Real.sqrt_nonneg _))

end NavierStokes.Linear
