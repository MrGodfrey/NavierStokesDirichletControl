module

public import NavierStokes.Pressure.LiftMomentum
public import NavierStokes.Pressure.LiftTime
public import NavierStokes.Pressure.LiftIntegrable
import Mathlib.Tactic.Ring

/-!
# From the homogeneous correction to momentum with pressure

The difference of the two weak integrands is the derivative of the
test paired with the lift. All terms are integrable before subtraction.
-/

@[expose] public section

namespace NavierStokes.Pressure
noncomputable section

open Set MeasureTheory Filter
open scoped ContDiff RealInnerProductSpace

variable {d : ℕ} {D : Domain d} {hd : d = 2 ∨ d = 3} {h T : ℝ}
  {w : D.VGraph} {y : D.gradientGraph (Point d)} {z : ℝ → D.VGraph} {u : D.Path}

theorem liftGraph_add_divFree (w : D.VGraph) (hy : D.DivFree y.val.fst)
    (h : ℝ) (z : ℝ → D.VGraph) (t : ℝ) :
    D.DivFree (D.liftGraph_add w y h z t).val.fst := by
  let S := D.solenoidal D.carrier
  exact S.add_mem (D.divFree_of_mem_H (D.VEmbed_mem (z t)).1)
    (S.add_mem (S.smul_mem (1 - min (t/h) 1) (D.divFree_of_mem_H (D.VEmbed_mem w).1))
      (S.smul_mem (min (t/h) 1) hy))

theorem LiftWeak.fullWeak (H : LiftWeak hd w y h z T) (hh : 0 < h) (hT : h ≤ T)
    (hz : MemLp z 2 (timeMeasure 0 T)) : FullWeak hd (D.liftGraph_add w y h z) 0 T := by
  intro φ hφ hc hs
  have hF := fullWeak_integrable hd (liftGraph_add_memLp w y h hz) hφ hc
  have hG : Integrable (liftProductRate w y h φ) (timeMeasure 0 T) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le (hh.le.trans hT)).mp
      (liftProductRate_interval w y h hφ 0 T)
  have ha : (∫ t, (-⟪D.VEmbed (deriv φ t), (D.liftGraph_add w y h z t).val.fst⟫ +
      fullRate hd (D.liftGraph_add w y h z t) (φ t)) +
      liftProductRate w y h φ t ∂timeMeasure 0 T) = 0 := by
    refine (integral_congr_ae ?_).trans (H φ hφ hc hs)
    apply ae_of_all
    intro t
    dsimp only
    rw [D.liftGraph_add_fst, inner_add_right, liftProductRate]
    ring
  rw [integral_add hF hG, liftProductRate_zero w y hh hT hφ hs, add_zero] at ha
  exact ha

theorem LiftWeak.momentum_sum (H : LiftWeak hd w y h z T) (hh : 0 < h) (hT : h ≤ T)
    (hy : D.DivFree y.val.fst) (hz : MemLp z 2 (timeMeasure 0 T))
    (he : ∀ᵐ t ∂timeMeasure 0 T,
      u t = D.VEmbed (z t) + Domain.liftPath (D.VEmbed w) y.val.fst h t) :
    ∃ p : D.Pressure 0 T, Domain.Momentum u 0 p := by
  have he' : ∀ᵐ t ∂timeMeasure 0 T, (D.liftGraph_add w y h z t).val.fst = u t :=
    he.mono fun _ ht => ht.symm
  exact (H.fullWeak hh hT hz).momentum
    ((full_value_memLp (liftGraph_add_memLp w y h hz)).ae_eq he') he'
    (ae_of_all _ (liftGraph_add_divFree w hy h z))

theorem LiftWeak.momentum (H : LiftWeak hd w y h z T) (hh : 0 < h) (hT : h ≤ T)
    (hy : D.DivFree y.val.fst) (hz : MemLp z 2 (timeMeasure 0 T))
    (he : ∀ᵐ t ∂timeMeasure 0 T,
      D.VEmbed (z t) = (u - Domain.liftPath (D.VEmbed w) y.val.fst h) t) :
    ∃ p : D.Pressure 0 T, Domain.Momentum u 0 p :=
  H.momentum_sum hh hT hy hz (Domain.ramp_sum_ae he)

end
end NavierStokes.Pressure
