module

public import NavierStokes.Harmonic.PlanarWave
public import NavierStokes.Harmonic.Nonlinear
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The planar response to the prescribed scalar load -/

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

variable {x : D.VGraph}

def baseCost (D : Domain 2) := 1 + 6*‖spaceMap D 2‖

theorem baseCost_ge (D : Domain 2) : 1 ≤ baseCost D :=
  le_add_of_nonneg_right (by positivity)

theorem corrected_bound (hw : PlanarData W f p 3 B) :
    Full 0 (corrected f W p 0).val (6*B^2) := by
  have hc := Full.total fun i => ((hw.wave i).force 0).lower (Nat.zero_le _)
  have hm := (((hw.full_f 0).lower (Nat.zero_le _)).plus hc).plus
    ((hw.full_p.lower (by decide : 0+1 ≤ 3)).spatial 0)
  refine hm.mono ?_
  rw [Fintype.card_fin]
  push_cast
  linarith

theorem planar_close (hl : WaveLaw D C) (hw : PlanarData W f p 3 B)
    (hB : 0 ≤ B) (hd : δ ∈ Ioc 0 1) (hδ : δ*M ≤ 1/4)
    (st : Setting (V := D.VGraph) (H := D.Velocity) D.massInclusion (G.forward D) a (a+h) M)
    (hx : ‖x‖ ≤ B^2) :
    Close (V := D.VGraph) (H := D.Velocity) D.massInclusion (G.forward D) a (a+h) x
      (bodySlice D (oscillating_continuous tones δ W f p))
      (modes (freq tones δ) (wavePath W))
      (factor M*(baseCost D*B^2) + 4*(cost M*(C*B*√δ))) := by
  have hs := st.close hd hδ (pulse_small D 0 _ hd (corrected_bound hw)
    (K := baseCost D*B^2) (by unfold baseCost; linarith only [sq_nonneg B]))
    (hx.trans (le_mul_of_one_le_left (sq_nonneg _) (baseCost_ge D)))
  have hz := hs.add (four_modes hl hw hB hd hδ st)
  rw [add_zero,zero_add] at hz
  have he : bodySlice D (oscillating_continuous tones δ W f p) =
      pulsePath D 0 (corrected f W p 0) + ∑ j, waveLoad (W j) (freq tones δ j) := by
    exact (body_pulse D _ (scalarBody tones W δ f p)).trans
      ((pulse_add _ _ _ _).trans (congrArg (pulsePath D 0 (corrected f W p 0) + ·)
        (pulse_injected tones W δ)))
  rw [he]
  exact hz

private theorem size_scalar {R X F : ℝ} (hR : 0 ≤ R) (hB : B ∈ Icc 0 1)
    (hd : δ ∈ Ioc 0 1) (h₀ : B*δ⁻¹^9 ≤ 1)
    (hx : 0 ≤ X) (hx' : X ≤ B^2) (hf : 0 ≤ F) (hf' : 4*F ≤ R*B*δ⁻¹^4) :
    (max X F)^2 ≤ (1+R)^2 * (B*√δ) := by
  have hb := hB.1
  have hδ := hd.1
  have hi : 1 ≤ δ⁻¹^4 := one_le_pow₀ ((one_le_inv₀ hd.1).mpr hd.2)
  have ht : B ≤ B * δ⁻¹^4 := le_mul_of_one_le_right hb hi
  have h : max X F ≤ (1+R)*B*δ⁻¹^4 := by
    apply max_le
    · exact (hx'.trans (pow_le_of_le_one hb hB.2 (by decide : 2 ≠ (0:ℕ)))).trans
        (by linarith only [ht,show 0 ≤ R*B*δ⁻¹^4 by positivity])
    · linarith only [hf,hf',show 0 ≤ B*δ⁻¹^4 by positivity]
  have hz : B*δ⁻¹^8 ≤ √δ := by
    calc
      _ = (B*δ⁻¹^9)*δ := by field_simp
      _ ≤ δ := mul_le_of_le_one_left hd.1.le h₀
      _ ≤ _ := le_sqrt_of_sq_le (by nlinarith only [hd.1,hd.2])
  exact (pow_le_pow_left₀ (hx.trans (le_max_left _ _)) h 2).trans
    (by linarith only [mul_le_mul_of_nonneg_left hz (show 0 ≤ (1+R)^2*B by positivity)])

theorem size_bound (hw : PlanarData W f p 3 B) (hh : h ∈ Ioc 0 1)
    (hB : B ∈ Icc 0 1) (hd : δ ∈ Ioc 0 1) (h₀ : B*δ⁻¹^9 ≤ 1) (hx : ‖x‖ ≤ B^2) :
    (max ‖x‖ ‖Strong.body D (oscillating_continuous tones δ W f p) a (a+h)‖)^2 ≤
      (1+multiplier D 0)^2 * (B*√δ) :=
  size_scalar (multiplier_nonneg D 0) hB hd h₀ (norm_nonneg _) hx (norm_nonneg _)
    (hw.control (by decide : 0+2 ≤ 3) hh hd hB le_rfl).2

theorem modes_off (hw : PlanarData W f p 3 B) :
    modes (freq tones δ) (wavePath W) (a+2*h/3) = 0 := by
  apply Finset.sum_eq_zero
  intro j _
  rw [wavePath,slice_zero D _ (hw.early j _ le_rfl),smul_zero]

end NavierStokes.Harmonic
