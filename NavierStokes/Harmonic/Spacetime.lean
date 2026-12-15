module

public import NavierStokes.Harmonic.Single
public import NavierStokes.Harmonic.Static
public import NavierStokes.Linear.SmoothingGap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Spatial paths of smooth wave profiles

The bounds are global in time. We will restrict them to the interval of
the evolution, which can be larger than the time support of the wave. -/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ContDiff RealInnerProductSpace
noncomputable section

namespace NavierStokes.Harmonic

open Domain Linear Linear.Smoothing Stress Stress.Line Stress.Osc Pressure Real
attribute [local instance] Linear.Smoothing.compactCarrier

variable {n : ℕ} {D : Domain n} {G : Background n} {a b t s h B δ K M : ℝ}
    {j : Fin n} {I : Set ℝ} {Q : Set (Point n)} {k : ℕ}

theorem slice_jet {F : ℝ → Point n → Point n} (hf : ContDiff ℝ ∞ F.uncurry)
    (hb : Full k F.uncurry B) (t : ℝ) : JetBound k (spatialPath D 2 hf) t (‖spaceMap D 2‖*B) := by
  have hc := Potential.slice_smooth (K := closure D.carrier) hf
  have hB := (hb (t,0)).nonneg
  refine JetBound.map (f := Potential.slice (closure D.carrier) hf) ?_ hc.contDiffAt _
  intro l hl
  refine ContinuousMultilinearMap.opNorm_le_bound hB fun v => ?_
  apply (ContinuousMap.norm_le _ (mul_nonneg hB (Finset.prod_nonneg fun _ _ => norm_nonneg _))).mpr
  intro x
  let L : C(closure D.carrier,Point n) →L[ℝ] Point n := ContinuousMap.evalCLM ℝ x
  have he := L.iteratedFDeriv_comp_left (x := t) hc.contDiffAt (i := l) (by simp)
  have hx := (iteratedFDeriv ℝ l (L ∘ Potential.slice (closure D.carrier) hf) t).le_opNorm v
  refine (congrArg norm (congrArg (fun F : ℝ [×l]→L[ℝ] Point n => F v) he.symm)).trans_le
    (hx.trans (mul_le_mul_of_nonneg_right ((hb.time hf t x) l hl)
      (Finset.prod_nonneg fun _ _ => norm_nonneg _)))

theorem slice_smooth {F : ℝ → Point n → Point n} (D : Domain n)
    (hf : ContDiff ℝ ∞ F.uncurry) : ContDiff ℝ ∞ (spatialPath D 2 hf) :=
  (spaceMap D 2).contDiff.comp (Potential.slice_smooth (K := closure D.carrier) hf)

theorem slice_zero {F : ℝ → Point n → Point n} (D : Domain n)
    (hf : ContDiff ℝ ∞ F.uncurry) (he : F t = 0) : spatialPath D 2 hf t = 0 := by
  apply Lp.ext
  exact (spatialPath_ae D 2 hf t).trans (he ▸ (Lp.coeFn_zero _ _ _).symm)

theorem slow_of_jet {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {A : ℝ → E} (ha : ContDiff ℝ ∞ A) (hb : ∀ t, JetBound 1 A t B)
    (hd : δ ∈ Ioc 0 1) (hk : δ*B ≤ K) : Slow δ K a b A := by
  refine ⟨ha.of_le (by simp),fun t _ => ?_,fun t _ => ?_⟩
  · exact (mul_le_mul_of_nonneg_left (hb t).base hd.1.le).trans hk
  · exact (mul_le_mul (pow_le_of_le_one hd.1.le hd.2 (by decide : 2 ≠ (0:ℕ)))
      (hb t).derivative.base (norm_nonneg _) hd.1.le).trans hk

def pulsePath (D : Domain n) (j : Fin n) (F : Smooth (SpaceTime n)) : D.Path :=
  spatialPath D 2 (pulse_smooth j F)

theorem pulse_ae (D : Domain n) (j : Fin n) (F : Smooth (SpaceTime n)) (t : ℝ) :
    ⇑(pulsePath D j F t) =ᵐ[D.bulk] fun x => atTime F t x • axis j :=
  spatialPath_ae D 2 (pulse_smooth j F) t

theorem pulse_norm {F : Smooth (SpaceTime n)} (hb : Full k F.val B) (D : Domain n)
    (j : Fin n) (t : ℝ) : ‖pulsePath D j F t‖ ≤ ‖spaceMap D 2‖ * B :=
  (slice_jet (D := D) (pulse_smooth j F) (hb.axis_pulse j) t).base

theorem wave_projection [NeZero n] (W : Wave D I Q j) (t : ℝ) (z : D.VGraph) :
    ⟪D.massInclusion z,spatialPath D 2 W.smooth t⟫ =
      ⟪D.massInclusion z,pulsePath D j W.H t⟫ := by
  rw [real_inner_comm,real_inner_comm (pulsePath D j W.H t),← sub_eq_zero,← inner_sub_left,
    L2.inner_def]
  refine (integral_congr_ae ?_).trans (no_pressure z (atTime_smooth W.φ t))
  filter_upwards [Lp.coeFn_sub (spatialPath D 2 W.smooth t) (pulsePath D j W.H t),
    spatialPath_ae D 2 W.smooth t,pulse_ae D j W.H t] with x hx hy hz
  rw [hx,Pi.sub_apply,hy,hz,W.field,add_sub_cancel_right]

end NavierStokes.Harmonic
