module

public import NavierStokes.Control.LowerTrace
public import NavierStokes.Control.RampEquation
public import NavierStokes.Energy.MixedTestFlux
import Mathlib.Tactic.Ring

/-!
# Momentum with a decreasing normal trace

The solution of the homogeneous correction equation and the lift are
added in the normal graph. The scalar product rule on the two sides
of the switch cancels the derivative of the lift.
-/

@[expose] public section

open Set Filter MeasureTheory
open scoped RealInnerProductSpace

noncomputable section

namespace NavierStokes.Domain

variable {d : ℕ} (D : Domain d) {Γ : Set (Point d)}
    (y : D.NormalGraph Γ) (h : ℝ) (z : ℝ → D.VGraph)

def lowerSum (t : ℝ) : D.NormalGraph Γ :=
  D.toNormalGraph Γ (z t) + (1 - min (t/h) 1) • y

theorem lowerSum_val (t : ℝ) : (D.lowerSum y h z t).val =
    D.toH1Graph (z t) + D.lowerGraph y.val h t := rfl

theorem lowerSum_fst (t : ℝ) : D.normalEmbed Γ (D.lowerSum y h z t) =
    D.VEmbed (z t) + liftPath (D.normalEmbed Γ y) 0 h t := by
  change D.VEmbed (z t) + (D.lowerGraph y.val h t).val.fst = _
  rw [D.lowerGraph_fst]
  rfl

theorem lowerSum_memLp {T : ℝ} (hz : MemLp z 2 (timeMeasure 0 T)) :
    MemLp (D.lowerSum y h z) 2 (timeMeasure 0 T) := by
  have hc : Continuous (fun t : ℝ => (1-min (t/h) 1) • y) := by fun_prop
  have hm := @MemLp.continuousLinearMap_comp ℝ ℝ D.VGraph (D.NormalGraph Γ)
    _ 2 (timeMeasure 0 T) _ (D.NormalGraph Γ).normedAddCommGroup _ _
    (D.normalGraphInnerProduct Γ).toNormedSpace z hz (D.toNormalGraph Γ)
  exact hm.add (continuous_time_mem_two hc 0 T)

end NavierStokes.Domain

namespace NavierStokes.Pressure

variable {d : ℕ} {D : Domain d} {Γ : Set (Point d)} {hd : d = 2 ∨ d = 3}
    {y : D.NormalGraph Γ} {h T : ℝ} {z : ℝ → D.VGraph}

private theorem lower_scalar (a b c d e f g : ℝ) (h : c + d = e + f - g) :
    (-(a+b) + c) + (d+b) = -a + e + f - g := by
  linarith only [h]

set_option maxHeartbeats 720000 in
theorem GraphWeak.of_lower (hh : 0 < h) (hT : h ≤ T)
    (hz : MemLp z 2 (timeMeasure 0 T))
    (H : GraphWeak hd z (D.driftForce hd (D.lowerDrift hd y.val h)
      (D.lowerLoad hd y.val h) z) 0 T) :
    FullWeak hd (fun t => (D.lowerSum y h z t).val) 0 T := by
  intro φ hφ hc hs
  have hm := D.normalGraph_memLp (D.lowerSum_memLp y h z hz)
  have hF := fullWeak_integrable hd hm hφ hc
  have hG : Integrable (D.lowerProductRate y.val h φ) (timeMeasure 0 T) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le (hh.le.trans hT)).mp
      (D.lowerProductRate_interval y.val h hφ 0 T)
  have ha : (∫ t, (-⟪D.VEmbed (deriv φ t), (D.lowerSum y h z t).val.val.fst⟫ +
      fullRate hd (D.lowerSum y h z t).val (φ t)) +
      D.lowerProductRate y.val h φ t ∂timeMeasure 0 T) = 0 := by
    refine (integral_congr_ae ?_).trans (H φ hφ hc hs)
    apply ae_of_all
    intro t
    have hrate : fullRate hd (D.lowerSum y h z t).val (φ t) +
        ⟪D.VEmbed (φ t), D.lowerSpeed y.val h t⟫ =
        ⟪(φ t).val.snd, (z t).val.snd⟫ + D.trilinear hd (z t) (z t) (φ t) -
          D.driftForce hd (D.lowerDrift hd y.val h) (D.lowerLoad hd y.val h) z t (φ t) :=
      corrected_rate hd (D.lowerGraph y.val h t) (z t) (D.lowerSpeed y.val h t)
        (D.normalEmbed_divFree Γ (D.lowerSum y h z t)) (φ t)
    have hf : (D.lowerSum y h z t).val.val.fst =
        D.VEmbed (z t) + Domain.liftPath y.val.val.fst 0 h t := D.lowerSum_fst y h z t
    dsimp only
    rw [hf,inner_add_right]
    exact lower_scalar _ ⟪D.VEmbed (deriv φ t), Domain.liftPath y.val.val.fst 0 h t⟫ _ _ _ _ _ hrate
  rw [integral_add hF hG,D.lowerProductRate_zero y.val hh hT hφ hs,add_zero] at ha
  exact ha

end NavierStokes.Pressure
