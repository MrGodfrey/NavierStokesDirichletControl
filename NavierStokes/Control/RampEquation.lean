module

public import NavierStokes.Control.RampLoad
public import NavierStokes.Energy.DriftSolution
public import NavierStokes.Control.RampFlux
import Mathlib.Tactic.Ring

/-!
# Recovering the physical equation after subtracting a lift

On compactly supported or zero-trace tests the derivative can be
transferred to the test even when the advecting field has a nonzero
normal trace. This identifies both mixed terms with the L⁴ drift.
-/

@[expose] public section

open Set MeasureTheory ContinuousLinearMap
open scoped RealInnerProductSpace

noncomputable section

namespace NavierStokes.Pressure

variable {d : ℕ} {D : Domain d} {hd : d = 2 ∨ d = 3}

theorem fullRate_flux (hd : d = 2 ∨ d = 3) (a : D.gradientGraph (Point d))
    (ha : D.DivFree a.val.fst) (v : D.VGraph) :
    fullRate hd a v = ⟪v.val.snd, a.val.snd⟫ +
      D.fluxDual (D.fourEmbed (Point d) hd a) (D.fourEmbed (Point d) hd a) v := by
  rw [fullRate, D.fluxDual_apply, D.mixedTrilinear_skew_full hd ha (Domain.fourEmbed_ae hd a),
    neg_neg]

theorem flux_add_pair (X A : D.VelocityFour) (v : D.VGraph) :
    D.fluxDual (X+A) (X+A) v = D.fluxDual X X v + D.fluxDual X A v +
      D.fluxDual A X v + D.fluxDual A A v := by
  simp only [D.fluxDual_apply,map_add,add_apply]
  ring

variable {w : D.VGraph} {y : D.gradientGraph (Point d)} {h T : ℝ} {z : ℝ → D.VGraph}

set_option maxHeartbeats 650000 in
theorem corrected_rate (hd : d = 2 ∨ d = 3) (a : D.gradientGraph (Point d))
    (u : D.VGraph) (s : D.Velocity)
    (ha : D.DivFree (D.toH1Graph u + a).val.fst) (v : D.VGraph) :
    fullRate hd (D.toH1Graph u + a) v + ⟪D.VEmbed v, s⟫ =
      ⟪v.val.snd,u.val.snd⟫ + D.trilinear hd u u v -
        (D.stationaryLoad hd a - D.load s + D.liftDrift hd a (D.VEmbedFour hd u)) v := by
  have hq : D.fourEmbed (Point d) hd (D.toH1Graph u + a) =
      D.VEmbedFour hd u + D.fourEmbed (Point d) hd a := by
    rw [map_add, D.fourEmbed_toH1Graph]
  have hf : (D.stationaryLoad hd a - D.load s + D.liftDrift hd a (D.VEmbedFour hd u)) v =
      D.stationaryLoad hd a v - D.load s v + D.liftDrift hd a (D.VEmbedFour hd u) v := rfl
  have hb : D.liftDrift hd a (D.VEmbedFour hd u) v =
      -D.fluxDual (D.fourEmbed (Point d) hd a) (D.VEmbedFour hd u) v -
       D.fluxDual (D.VEmbedFour hd u) (D.fourEmbed (Point d) hd a) v := rfl
  have hload : D.load s v = ⟪D.VEmbed v,s⟫ := (D.load_apply s v).trans (real_inner_comm _ _)
  rw [fullRate_flux hd _ ha,hq,
    show (D.toH1Graph u + a).val.snd = u.val.snd + a.val.snd from rfl,
    inner_add_right, flux_add_pair, D.trilinear_eq_fluxDual,hf,hb,D.stationaryLoad_apply,
    hload]
  ring

theorem lift_rate (hd : d = 2 ∨ d = 3) (hy : D.DivFree y.val.fst)
    (h : ℝ) (w : D.VGraph) (z : ℝ → D.VGraph) (t : ℝ) (v : D.VGraph) :
    fullRate hd (D.liftGraph_add w y h z t) v + ⟪D.VEmbed v, liftSpeed w y h t⟫ =
      ⟪v.val.snd, (z t).val.snd⟫ + D.trilinear hd (z t) (z t) v -
        D.driftForce hd (D.rampDrift hd w y h) (D.rampLoad hd w y h) z t v := by
  exact corrected_rate hd (D.liftGraph w y h t) (z t) (liftSpeed w y h t)
    (liftGraph_add_divFree w hy h z t) v

theorem GraphWeak.of_ramp (hy : D.DivFree y.val.fst)
    (H : GraphWeak hd z (D.driftForce hd (D.rampDrift hd w y h) (D.rampLoad hd w y h) z) 0 T) :
    LiftWeak hd w y h z T := by
  intro φ hφ hc hs
  refine (integral_congr_ae ?_).trans (H φ hφ hc hs)
  apply ae_of_all
  intro t
  dsimp only
  rw [add_assoc, lift_rate hd hy]
  ring

end NavierStokes.Pressure
