module

public import NavierStokes.Linear.SmoothingTransfer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Quantitative convolution error against a unit final-value adjoint -/


@[expose] public section

open Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology NNReal
noncomputable section
namespace NavierStokes.Linear

open Domain Strong Stokes

open scoped ContDiff
namespace Smoothing

variable {n : ℕ} [NeZero n] {D : Domain n} {a b c s h σ : ℝ}
    {G : Background n} {S K : Set (Point n)} {f : ℝ → D.Velocity}

attribute [local instance] compactCarrier

open Pressure
set_option maxHeartbeats 600000

variable {x y : D.VGraph} {M : ℝ} {v : ℝ → D.VGraph} {p : ℝ → D.Velocity}

theorem tested (hs : Supported D G S a (a+h) (a+h/3) (h/6) x f)
    (hh : h ∈ Ioc 0 1) (ht : s ∈ Icc (a+3*h/4) (a+h)) (hσ : 0 < σ) (hr : σ ≤ h/12)
    (hB : BoundedDrift (V := D.VGraph) (H := D.Velocity) (G.reversed D a s) a s M)
    (hy : ‖D.massInclusion y‖ = 1)
    (k : Solution (V := D.VGraph) (H := D.Velocity) D.massInclusion (G.reversed D a s) a s y 0 v p) :
    |(∫ t, ⟪bodySlice D (field_smooth σ hs.mem).continuous t,D.massInclusion (v (reflect a s t))⟫
        ∂timeMeasure a s) - (∫ t, ⟪f t,D.massInclusion (v (reflect a s t))⟫ ∂timeMeasure a s)| ≤
      (σ + Real.sqrt σ) * regularCost M (h/12) * ‖hs.mem.toLp _‖ := by
  let U := fun t => D.massInclusion (v (reflect a s t))
  obtain ⟨L,hL⟩ := spaceL D hσ
  have hc : ContinuousOn U (Icc a s) :=
    D.massInclusion.continuous.comp_continuousOn
      (k.strong.continuous.comp (reflect_continuous a s).continuousOn (fun _ hz => reflect_mem hz))
  have hu := Energy.Galerkin.continuous_memLp_two hc
  have hv := Energy.Galerkin.continuous_memLp_two (L.continuous.comp_continuousOn hc)
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc] at hu hv
  have hn : 0 ≤ regularCost M (h/12) := Real.sqrt_nonneg _
  refine transfer_bound hs hh ht hσ hr (fun t => hL (U t)) hv hu (by positivity) ?_
  obtain ⟨hV,hp,hd⟩ := k.regular_part D.massInclusion_compact D.massInclusion_injective
    (show 0 < h/12 by linarith) (by linarith [ht.1,hh.1]) (by linarith [ht.2,hh.2]) hy hB
  intro t h₁ z hz
  have hz' := abs_le.mp hz
  have ha : reflect a s t ∈ Icc (a+h/12) s := by
    unfold reflect
    constructor <;> linarith [h₁.1,h₁.2,ht.1]
  have hb : reflect a s z ∈ Icc (a+h/12) s := by
    unfold reflect
    constructor <;> linarith [h₁.1,h₁.2,ht.1]
  have he := k.holder_of_rate hp (by linarith) ha hb
  rw [show reflect a s z - reflect a s t = t-z by unfold reflect; ring] at he
  rw [add_mul,hL]
  simp only [← dist_eq_norm]
  refine (dist_triangle _ (U z) _).trans (add_le_add ?_ ?_)
  · rw [dist_eq_norm]
    exact (spatial_gap hσ (v (reflect a s z))).trans (mul_le_mul_of_nonneg_left (hV _ hb) hσ.le)
  · rw [dist_eq_norm]
    exact he.trans (mul_le_mul (Real.sqrt_le_sqrt hz) hd (norm_nonneg _) (Real.sqrt_nonneg _))

end Smoothing
end NavierStokes.Linear
