module

public import NavierStokes.Harmonic.ExteriorResidual
public import NavierStokes.Three.ExteriorLayerUniform
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A single exterior mode for the actual linear equation -/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ContDiff RealInnerProductSpace
noncomputable section

namespace NavierStokes.Harmonic

open Domain Linear Linear.Smoothing Stress Stress.Line Stress.Osc Pressure Real
attribute [local instance] Linear.Smoothing.compactCarrier

open Three

variable {D : Domain 3} {Q : Set (Point 3)} {ι J : Type} {T : D.TubeWidth}
    {G : Background 3} {a b s t h τ B C K κ δ m : ℝ} {M : Exterior D Q ι}
    {j : ι × Bool} {α : ι → Smooth ℝ} {X : Osc.Field 3}

open Stress.Rotation

variable (P : EdgeCancel M j G s t) (T : D.TubeWidth)
    (R : M.oneResponse T s t j P.modes δ C κ) (α : ι → Smooth ℝ)

theorem trial_smooth :
    ContDiff ℝ ∞ (modulate (α j.1).val (M.oneField T j R)).uncurry :=
  modulate_smooth (α j.1).regular (M.oneField_smooth T j P R)

def trialPath : D.Path := bodySlice D (trial_smooth P T R α).continuous

theorem trial_ae (τ : ℝ) :
    ⇑(trialPath P T R α τ) =ᵐ[D.bulk] fun x =>
      (α j.1).val τ • M.oneField T j R τ x :=
  bodySlice_ae D (trial_smooth P T R α).continuous τ

theorem single_exterior
    (hg : ∀ τ ∈ Icc s t, D.SmoothSolenoidal (G.slice τ))
    (hw : ∀ τ ∈ Icc s t, EqOn (G.slice τ) 0 (frontier D.carrier))
    (hC : 0 ≤ C) (hκ : 0 < κ) (m : ℝ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ {a b δ B : ℝ} (R : M.oneResponse T s t j P.modes δ C κ),
      R.LeadingC1 → s ≤ a → b ≤ t → δ ∈ Ioc 0 1 → δ*m ≤ 1/4 → 0 ≤ B →
      Setting (V := D.VGraph) (H := D.Velocity) D.massInclusion (G.forward D) a b m →
      ∀ α : ι → Smooth ℝ, (∀ τ, JetBound 3 (α j.1).val τ B) → (α j.1).val a = 0 →
      Close (V := D.VGraph) (H := D.Velocity) D.massInclusion (G.forward D) a b 0
        (pulsePath D 2 (frequencyInput M α j δ)) (trialPath P T R α)
        (L*B*δ*√δ) := by
  obtain ⟨L,hL,hl⟩ := residual_primitive P T hw hC hκ
  have hm := factor_pos m
  refine ⟨factor m*L,by positivity,?_⟩
  intro a b δ B R hr ha hb hd hδ hB st α hα h₀
  have hp := hl R hr ha hb hd hB α hα
  have hδ' := hd.1
  have hi := Icc_subset_Icc ha hb
  rw [show factor m*L*B*δ*√δ = factor m*(L*B*δ*√δ) by ring]
  refine trial_plus (trial_smooth P T R α) st hd hδ hp (by positivity)
    (fun τ ht => hg τ (hi ht)) ?_ (fun τ ht => M.oneField_sol T j P R (hi ht) _) ?_ ?_
  · rw [modulate,h₀,zero_smul]
  · intro τ ht x hx
    change (α j.1).val τ • M.oneField T j R τ x = 0
    rw [M.oneField_wall T j R (hi ht) hx,smul_zero]
  intro τ ht
  have hs := exteriorPressure_smooth P R α τ
  refine ⟨(-1:ℝ) • exteriorPressure P R α τ,hs.const_smul (-1:ℝ),?_⟩
  filter_upwards [Lp.coeFn_add (pulsePath D 2 (frequencyInput M α j δ) τ)
    (bodySlice D (remainder_smooth P R α).continuous τ),
    pulse_ae D 2 (frequencyInput M α j δ) τ,
    bodySlice_ae D (remainder_smooth P R α).continuous τ,ae_restrict_mem D.isOpen.measurableSet]
    with x h₁ h₂ h₃ hx
  rw [h₁,Pi.add_apply,h₂,h₃,exterior_identity P R α hd.1 (Ioo_subset_Ioo ha hb ht) hx,
    grad_scale hs,neg_one_smul,add_right_comm _ _ (remainder P R α τ x)]
  unfold Smoothing.pulse Function.uncurry
  abel

end NavierStokes.Harmonic
