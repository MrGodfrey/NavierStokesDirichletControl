module

public import NavierStokes.Linear.SmoothingPhysical
import Mathlib.Tactic.Positivity

/-! # Endpoint gain for the actual one-component load -/


@[expose] public section

open Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology NNReal
noncomputable section
namespace NavierStokes.Linear

open Domain Strong Stokes

open scoped ContDiff
namespace Smoothing

open Stress Stress.Line Stress.Osc Pressure
attribute [local instance] compactCarrier

variable {n : ℕ} {D : Domain n} {a b h A B δ E : ℝ} {k : ℕ}
    {Q : Set (Point n)} {j : Fin n} {ι : Type} [Fintype ι]

def oscillating (m : ι → ℕ) (δ : ℝ) (W : ι → Wave D (Ioo a b) Q j)
    (f : Fin n → Smooth (SpaceTime n)) (p : Smooth (SpaceTime n)) :=
  singleForce j (scalarBody m W δ f p)

theorem oscillating_continuous (m : ι → ℕ) (δ : ℝ) (W : ι → Wave D (Ioo a b) Q j)
    (f : Fin n → Smooth (SpaceTime n)) (p : Smooth (SpaceTime n)) :
    Continuous (oscillating m δ W f p) := (singleForce_smooth _ _).continuous

theorem oscillating_support (m : ι → ℕ) (δ : ℝ) (W : ι → Wave D (Ioo a b) Q j)
    {f : Fin n → Smooth (SpaceTime n)} (hf : ∀ i, Inside (Ioo a b ×ˢ Q) (f i))
    {p : Smooth (SpaceTime n)} (hp : Inside (Ioo a b ×ˢ Q) p) :
    tsupport (oscillating m δ W f p) ⊆ Ioo a b ×ˢ Q :=
  (singleForce_support _ _).trans (scalarBody_inside hf hp m W δ).2

structure GainFactors where
  forward : ℝ
  backward : ℝ
  C : ℝ
  N : ℕ
  R : ℝ
  M : ℕ
  hC : 1 ≤ C
  hR : 1 ≤ R

def GainFactors.early (Y : GainFactors) (D : Domain n) (l k : ℕ) (h δ A B E : ℝ) :=
  waveCost n l k δ (‖spaceMap D 2‖*A) (‖spaceMap D 4‖*B) (Y.C * (h/8)⁻¹^Y.N) +
    n * (Y.R * (h/8)⁻¹^Y.M) * (2*(l * (‖spaceMap D 2‖*B))+E) * E

theorem GainFactors.early_nonneg (Y : GainFactors) (D : Domain n) (l k : ℕ)
    (hh : 0 < h) (hδ : 0 < δ) (hA : 0 ≤ A) (hB : 0 ≤ B) (hE : 0 ≤ E) :
    0 ≤ Y.early D l k h δ A B E := by
  have hc := zero_lt_one.trans_le Y.hC
  have hr := zero_lt_one.trans_le Y.hR
  unfold GainFactors.early waveCost
  positivity

def GainFactors.cost (Y : GainFactors) (D : Domain n) (hd : n=2 ∨ n=3) (l k : ℕ)
    (h δ A B E r σ : ℝ) :=
  4 * Real.exp (Y.forward^2*(h/8)/2) *
    (Y.early D l k h δ A B E + lateCost D hd Y.backward E + r*σ) / Real.sqrt (h/8)

theorem wave_gain [NeZero n] (D : Domain n) (G : Background n) (hd : n=2 ∨ n=3)
    (s t : ℝ) (k : ℕ) :
    ∃ Y : GainFactors, ∀ {a h : ℝ}, s ≤ a → a+h ≤ t → h ∈ Ioc 0 1 →
      ∀ {ι : Type} [Fintype ι] {m : ι → ℕ} {δ A B E r σ : ℝ}
        {K Q : Set (Point n)} {j : Fin n} {x : D.VGraph}
        {u w : ℝ → D.VGraph} {d e : D.Path}
        {f : Fin n → Smooth (SpaceTime n)} {p : Smooth (SpaceTime n)}
        {W : ι → Wave D (Ioo a (a+3*h/4)) Q j}
        {L : Strong.Force D.Velocity a (a+h)} {r₀ : ℝ},
      Function.Injective m → (∀ i, 0 < m i) → 0 < δ → 0 ≤ A → 0 ≤ B → 0 ≤ E →
      SmoothControl D G K a h x σ r (assemble f).uncurry u e →
      (∀ i, Inside (Ioo a (a+3*h/4) ×ˢ Q) (f i)) → Inside (Ioo a (a+3*h/4) ×ˢ Q) p →
      (∀ i, i ≠ j → corrected f W p i = 0) → WaveJets W k A B →
      Perturbation hd (G.forward D) a (a+h) x
        (bodySlice D (oscillating_continuous m δ W f p)) w d L r₀ →
      Propagates w (bodySlice D (oscillating_continuous m δ W f p)) a (a+h) →
      (∀ τ ∈ Ioo a (a+3*h/4), ‖D.massInclusion (w τ)-modes (freq m δ) (wavePath W) τ‖ ≤ E) →
      (∀ τ ∈ Ioo (a+3*h/4) (a+7*h/8), ‖w τ‖ ≤ E) →
      ‖w (a+h)‖ ≤ Y.cost D hd (Fintype.card ι) k h δ A B E r σ := by
  obtain ⟨X,_,hX⟩ := exists_drift_bound s t (G.forward_smooth D).continuous
  obtain ⟨Z,_,hZ⟩ := exists_drift_bound s t (G.backward_smooth D).continuous
  obtain ⟨C,hC,N,hN⟩ := wave_profile D G hd s t k
  obtain ⟨R,hR,M,hM⟩ := profile_cost D G hd s t
  let Y : GainFactors := ⟨X,Z,C,N,R,M,hC,hR⟩
  refine ⟨Y,?_⟩
  intro a h ha hb hh ι _ m δ A B E r σ K Q j x u w d e f p W L r₀ hi hm hδ hA hB hE
    hc hf hp he hw hu hg hgap htail
  have hF := oscillating_continuous m δ W f p
  obtain ⟨z,P,H,hz⟩ := hw.input hA hB hd m δ f p he (bodySlice_ae D hc.smooth.continuous)
  have hj := hN ha hb hh hz (Separated.natural hi hm hδ) (by positivity)
  have ha₀ := hM ha hb hh hj (bodySlice_continuous D hF)
    (bodySlice_continuous D hc.smooth.continuous) hu.equation.strong.continuous
    (hw.modes_bound hB (freq m δ)) hgap
  exact hc.gain hF hu hg hh (hX.restrict ha hb) (hZ.restrict ha hb)
    (fun z h => (oscillating_support m δ W hf hp h).1.2.le)
    htail (Y.early_nonneg D (Fintype.card ι) k hh.1 hδ hA hB hE) ha₀

end Smoothing
end NavierStokes.Linear
