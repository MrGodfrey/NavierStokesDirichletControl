module

public import NavierStokes.Harmonic.Spacetime
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The planar waves uniformly on shrinking time intervals -/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ContDiff RealInnerProductSpace
noncomputable section

namespace NavierStokes.Harmonic

open Domain Linear Linear.Smoothing Stress Stress.Line Stress.Osc Pressure Real
attribute [local instance] Linear.Smoothing.compactCarrier

variable {D : Domain 2} {G : Background 2} {a b t s h B δ K M C : ℝ}
    {S : Set (Point 2)} {k : ℕ} {f : Fin 2 → Smooth (SpaceTime 2)} {p : Smooth (SpaceTime 2)}
    {W : Fin 4 → Wave D (Ioo a (a+3*h/4)) S 0}

def WaveLaw (D : Domain 2) (C : ℝ) : Prop :=
  ∀ {a b B δ : ℝ} {S : Set (Point 2)} {I : Set ℝ} {w : Wave D I S 0},
    0 ≤ B → δ ∈ Ioc 0 1 → WaveBounds 3 w B (B^2) →
    Profile (V := D.VGraph) (H := D.Velocity) D.massInclusion δ (C*B*√δ) a b
      (spatialPath D 2 w.smooth) ∧
    Slow δ (C*B*√δ) a b (pulsePath D 0 (scalarHeat w.H))

theorem wave_law (D : Domain 2) : ∃ C, 0 ≤ C ∧ WaveLaw D C := by
  obtain ⟨Y,hY,hw⟩ := static_wave D
  let L := ‖spaceMap D 2‖
  have hL : 0 ≤ L := norm_nonneg (spaceMap D 2)
  refine ⟨Y + 3*L,by positivity,?_⟩
  intro a b B δ S I w hB hd h
  have hs : δ ≤ √δ := Real.le_sqrt_of_sq_le (by nlinarith only [hd.1,hd.2])
  have h₀ := mul_le_mul_of_nonneg_right hs (mul_nonneg hL hB)
  have h₁ := mul_nonneg (mul_nonneg hY hB) (sqrt_nonneg δ)
  have h₂ := mul_nonneg (mul_nonneg hL hB) (sqrt_nonneg δ)
  have hv := slice_jet (D := D) w.smooth (h.velocity.lower (by decide : 2 ≤ 3))
  have hp := h.input.heat.axis_pulse (0 : Fin 2)
  refine ⟨⟨slice_smooth D w.smooth,by positivity,?_,?_⟩,?_⟩
  · intro t _ q
    have hx := hw w hB hd (h.velocity.lower (by decide : 1 ≤ 3)) t q
    have hδ := hd.1
    exact hx.trans (mul_le_mul_of_nonneg_right (by linarith only [h₂]) (by positivity))
  · exact slow_of_jet (ContDiff.deriv' ((slice_smooth D w.smooth).of_le (by simp)))
      (fun t => (hv t).derivative) hd (by change δ*(L*B) ≤ _; linarith only [h₀,h₁,h₂])
  · exact slow_of_jet (slice_smooth D (pulse_smooth 0 (scalarHeat w.H)))
      (slice_jet (D := D) _ hp) hd
      (by change δ*(L*(B+↑(2:ℕ)*B)) ≤ _; push_cast; linarith only [h₀,h₁])

theorem tone_range (hd : 0 < δ) (j : Fin 4) :
    1 ≤ δ^2 * freq tones δ j ∧ δ^2 * freq tones δ j ≤ 4 := by
  rw [freq,mul_div_cancel₀ _ (pow_ne_zero 2 hd.ne')]
  have hh : tones j ≤ 4 := j.isLt
  constructor
  · exact_mod_cast (show 1 ≤ tones j from tones_pos j)
  · exact_mod_cast hh

def waveLoad {I : Set ℝ} (w : Wave D I S 0) (ν : ℝ) :=
  forcing ν (pulsePath D 0 (scalarHeat w.H)) (pulsePath D 0 w.H)

theorem four_modes (hl : WaveLaw D C) (hw : PlanarData W f p 3 B)
    (hB : 0 ≤ B) (hd : δ ∈ Ioc 0 1) (hδ : δ*M ≤ 1/4)
    (st : Setting (V := D.VGraph) (H := D.Velocity) D.massInclusion (G.forward D) a b M) :
    Close (V := D.VGraph) (H := D.Velocity) D.massInclusion (G.forward D) a b 0
      (∑ j, waveLoad (W j) (freq tones δ j))
      (modes (freq tones δ) (wavePath W)) (4*(cost M*(C*B*√δ))) := by
  have hj (j : Fin 4) := hl (a := a) (b := b) hB hd (hw.wave j)
  have hx (j : Fin 4) : spatialPath D 2 (W j).smooth a = 0 := by
    obtain ⟨K,_,hk,hz⟩ := (W j).compact_time
    exact slice_zero D _ (hz _ fun ha => (lt_irrefl a) (hk ha).1)
  have hm := Close.sum (fun j => st.single hd hδ (tone_range hd.1 j).1 (tone_range hd.1 j).2
    (hj j).1 (hj j).2 (hx j) (fun t _ => wave_projection (W j) t)) Finset.univ
  have he : modes (freq tones δ) (wavePath W) =
      ∑ j, (fun t => cos (freq tones δ j*t) • spatialPath D 2 (W j).smooth t) := by
    funext t
    rw [Finset.sum_apply]
    rfl
  rw [he]
  rw [Finset.card_univ,Fintype.card_fin,Nat.cast_ofNat] at hm
  exact hm

end NavierStokes.Harmonic
