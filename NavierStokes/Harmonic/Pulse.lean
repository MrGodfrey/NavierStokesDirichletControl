module

public import NavierStokes.Harmonic.Spacetime
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Exact bulk decomposition of an injected scalar control -/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ContDiff RealInnerProductSpace
noncomputable section

namespace NavierStokes.Harmonic

open Domain Linear Linear.Smoothing Stress Stress.Line Stress.Osc Pressure Real
attribute [local instance] Linear.Smoothing.compactCarrier

variable {n : ℕ} {D : Domain n} {G : Background n} {a b t s h B δ K M : ℝ}
    {j : Fin n} {I : Set ℝ} {Q : Set (Point n)} {k : ℕ}

theorem pulse_add (D : Domain n) (j : Fin n) (F H : Smooth (SpaceTime n)) :
    pulsePath D j (F+H) = pulsePath D j F + pulsePath D j H := by
  funext t
  apply Lp.ext
  rw [Pi.add_apply]
  filter_upwards [pulse_ae D j (F+H) t,pulse_ae D j F t,pulse_ae D j H t,
    Lp.coeFn_add (pulsePath D j F t) (pulsePath D j H t)] with x h₁ h₂ h₃ h₄
  rw [h₁,h₄,Pi.add_apply,h₂,h₃,atTime,map_add,add_smul]
  rfl

theorem body_pulse (D : Domain n) (j : Fin n) (F : Smooth (SpaceTime n)) :
    bodySlice D (singleForce_smooth j F).continuous = pulsePath D j F := by
  funext t
  apply Lp.ext
  exact (bodySlice_ae D (singleForce_smooth j F).continuous t).trans (pulse_ae D j F t).symm

theorem pulse_zero (D : Domain n) (j : Fin n) (F : Smooth (SpaceTime n))
    (ht : ∀ x, F.val (t,x) = 0) : pulsePath D j F t = 0 := by
  refine slice_zero D _ ?_
  funext x
  change F.val (t,x) • axis j = 0
  rw [ht,zero_smul]

theorem pulse_small (D : Domain n) (j : Fin n) (F : Smooth (SpaceTime n))
    (hd : δ ∈ Ioc 0 1) (hf : Full k F.val B) (hk : ‖spaceMap D 2‖ * B ≤ K) :
    Primitive (V := D.VGraph) (H := D.Velocity) D.massInclusion δ K a b (pulsePath D j F) :=
  Primitive.of_norm D.VEmbed_norm_le hd (slice_smooth D _).continuous.continuousOn
    (fun t _ => (pulse_norm hf D j t).trans hk)

variable {ι : Type} [Fintype ι]

theorem pulse_injected (m : ι → ℕ) (W : ι → Wave D I Q j) (δ : ℝ) :
    pulsePath D j (injected m W δ) =
      ∑ i, forcing (freq m δ i) (pulsePath D j (scalarHeat (W i).H))
        (pulsePath D j (W i).H) := by
  funext t
  apply Lp.ext
  rw [Finset.sum_apply]
  exact (pulse_ae D j (injected m W δ) t).trans (loads_ae m δ W t
    (P := fun i => pulsePath D j (scalarHeat (W i).H))
    (H := fun i => pulsePath D j (W i).H)
    (fun i => pulse_ae D _ _ t) (fun i => pulse_ae D _ _ t)).symm

theorem setting_of_drift
    (hb : Drift (V := D.VGraph) (H := D.Velocity) s t M (G.forward D))
    (ha : s ≤ a) (ht : a+h ≤ t) (hh : h ∈ Ioc 0 1) :
    Setting (V := D.VGraph) (H := D.Velocity) D.massInclusion (G.forward D) a (a+h) M :=
  ⟨le_add_of_nonneg_right hh.1.le,by simpa using hh.2,D.massInclusion_compact,
    D.massInclusion_injective,D.VEmbed_norm_le,hb.restrict ha ht⟩

end NavierStokes.Harmonic
