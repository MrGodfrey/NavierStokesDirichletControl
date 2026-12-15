module

public import NavierStokes.BoundaryDirection.WaveBounds
public import NavierStokes.BoundaryDirection.WaveConvert
public import NavierStokes.BoundaryDirection.ChoiceStep
import Mathlib.Tactic.Positivity

/-! # Uniform normal perturbation on the shrinking windows of the contraction argument -/

@[expose] public section

open Set MeasureTheory
open scoped ContDiff RealInnerProductSpace
noncomputable section

namespace NavierStokes.BoundaryDirection

open Linear NormalWave Domain

variable {d : ℕ} {D : Domain d} {T : D.TubeWidth} {z : Point d} {Γ : Set (Point d)}
    [Fintype (Index D z)]

set_option maxHeartbeats 800000 in
theorem Patch.wave_supply [NeZero d] (S : Patch T z Γ) (p q : ℝ) :
    Linear.Boundary.WaveSupply S p q := by
  intro k m
  obtain ⟨n,_,h⟩ := Blocks.build_uniform (ι:=Band D z) T (k+4)
  refine ⟨max n m,?_⟩
  intro M hM
  obtain ⟨L,_,hl⟩ := h hM
  obtain ⟨A,hA,ha⟩ := Blocks.wave_bounds T (bandTone (D:=D) (z:=z)) k L
  obtain ⟨C,hC,hc⟩ := S.scalar_step p q m
  refine ⟨max A C,hA.trans (le_max_left ..),?_⟩
  intro a h σ B δ ε G U hp hq hB hb hd hσ hs H hu hm hg hgt hgw hG
  have hv (i) : (H.driver i).Bound n B :=
    ⟨fun y => ((H.bound i).1 y).lower (le_max_left ..),
      fun y hy => ((H.bound i).2 y hy).lower (le_max_left ..)⟩
  have hU : NormalOuter.BoundOn D (Window.shrinking a hσ hs).span n U M := by
    rw [Window.shrinking_span]
    exact fun t ht x hx => (hm t ht x hx).lower (le_max_left ..)
  obtain ⟨X⟩ := hl isCompact_Icc hu hU hB.le hv
  obtain ⟨W⟩ := ha X le_rfl hb δ hd
  obtain ⟨g,hg',hj,hw⟩ := hc hp hq hB.le hd hσ hs H (le_max_right ..) hg hgt hgw hG
  refine W.to_step (Window.shrinking_span a hσ hs) (by positivity)
    (mul_le_mul_of_nonneg_right (le_max_left ..) hB.le) hd.1 hg' ?_
    (H.scalar_wall hd.1 hgt hσ hs hw X)
  intro y
  exact (hj y).mono (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_right ..) hB.le) (by positivity))
    (pow_nonneg (inv_nonneg.mpr hd.1.le) _))

end NavierStokes.BoundaryDirection
