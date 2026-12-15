module

public import NavierStokes.Linear.SmoothingLate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Reduction of one nonlinear interval to early-time adjoint tests -/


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

open Pressure Smoothing
variable [NeZero n]

def Early (D : Domain n) (hd : n = 2 ∨ n = 3) (G : Background n) (a h : ℝ)
    (f g : ℝ → D.Velocity) (w : ℝ → D.VGraph) (L : ℝ) : Prop :=
  ∀ (y : D.VGraph) (v : ℝ → D.VGraph) (l : D.Path), ‖D.massInclusion y‖ = 1 →
    Solution D.massInclusion (G.reversed D a (a+7*h/8)) a (a+7*h/8) y 0 v l →
    (∫ t, residual D hd a (a+7*h/8) f g w v t ∂timeMeasure a (a+3*h/4)) ≤ L

def lateCost (D : Domain n) (hd : n = 2 ∨ n = 3) (M A : ℝ) :=
  triNorm D hd * A^2 * (1+Real.exp (M^2))

variable {A B : ℝ}

omit [NeZero n] in
theorem Early.tests (he : Early D hd G a h f g w L)
    (hh : h ∈ Ioc 0 1)
    (hM : BoundedDrift (V := D.VGraph) (H := D.Velocity) (G.backward D) a (a+h) M)
    (hf : Continuous f) (hg : Continuous g) (hw : ContinuousOn w (Icc a (a+h)))
    (hz : ∀ t ∈ Ioo (a+3*h/4) (a+7*h/8), f t = g t)
    (hu : ∀ t ∈ Ioo (a+3*h/4) (a+7*h/8), ‖w t‖ ≤ A) :
    Tests D hd G a (a+7*h/8) f g w (L + lateCost D hd M A) := by
  intro y v l hy hv
  have hs : a+7*h/8 ≤ a+h := by linarith [hh.1]
  have ha : a ≤ a+3*h/4 := by linarith [hh.1]
  have hc : a+3*h/4 ≤ a+7*h/8 := by linarith [hh.1]
  have hb : BoundedDrift (V := D.VGraph) (H := D.Velocity)
      (G.reversed D a (a+7*h/8)) a (a+7*h/8) M :=
    ⟨(G.reversed_smooth D _ _).continuous.continuousOn,fun _ ht =>
      hM.bound _ (Icc_subset_Icc le_rfl hs (reflect_mem ht))⟩
  rw [split_test hd hf hg (hw.mono (Icc_subset_Icc le_rfl hs)) hv.strong.continuous ha hc]
  exact add_le_add (he y v l hy hv) (late hd hv hb hy ha hc (by linarith [hh.2]) hz hu)

theorem SmoothControl.gain (k : SmoothControl D G K a h x σ R F u e)
    {Q : Strong.Force D.Velocity a (a+h)} (hH : Continuous H)
    (hp : Perturbation hd (G.forward D) a (a+h) x (bodySlice D hH) w d Q m)
    (hg : Propagates w (bodySlice D hH) a (a+h))
    (hh : h ∈ Ioc 0 1) (hB : BoundedDrift (V := D.VGraph) (H := D.Velocity) (G.forward D) a (a+h) B)
    (hM : BoundedDrift (V := D.VGraph) (H := D.Velocity) (G.backward D) a (a+h) M)
    (hz : ∀ z ∈ tsupport H, z.1 ≤ a+3*h/4)
    (hu : ∀ t ∈ Ioo (a+3*h/4) (a+7*h/8), ‖w t‖ ≤ A)
    (hL : 0 ≤ L)
    (he : Early D hd G a h (bodySlice D hH) (bodySlice D k.smooth.continuous) w L) :
    ‖w (a+h)‖ ≤ 4 * Real.exp (B^2*(h/8)/2) * (L + lateCost D hd M A + R*σ) /
      Real.sqrt (h/8) := by
  have hk (z) (ht : z ∈ tsupport F) : z.1 ≤ a+3*h/4 := by
    linarith [(k.support ht).1.2,hh.1]
  have hl : 0 ≤ lateCost D hd M A := mul_nonneg
    (mul_nonneg (tri_nonneg D hd) (sq_nonneg _)) (by positivity)
  refine k.terminal hp hg hh.1 hB ?_ (add_nonneg hL hl)
    (he.tests hh hM (bodySlice_continuous D hH) (bodySlice_continuous D k.smooth.continuous)
      hp.equation.strong.continuous ?_ hu)
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact switched_off hH hz (by linarith [ht.1,hh.1])
  · intro t ht
    exact (switched_off hH hz ht.1).trans (switched_off k.smooth.continuous hk ht.1).symm

end NavierStokes.Linear
