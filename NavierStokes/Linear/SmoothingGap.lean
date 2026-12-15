module

public import NavierStokes.Linear.SmoothingBounds
public import NavierStokes.Strong.Amplitude
public import NavierStokes.Iteration.Rule
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # Passing an approximation estimate through the actual strong solution -/


@[expose] public section

open Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology NNReal
noncomputable section
namespace NavierStokes.Linear

open Domain Strong Stokes

open scoped ContDiff
namespace Smoothing

open Stress Stress.Line Stress.Osc Pressure Real
open Stress.BoxVolume
variable {D : Domain 2} {a h r σ δ B : ℝ} {d k : ℕ} {S K : Set (Point 2)}
    {G : Background 2} {x : D.VGraph}
    {f : Fin 2 → Smooth (SpaceTime 2)} {p : Smooth (SpaceTime 2)}
    {W : Fin 4 → Wave D (Ioo a (a+3*h/4)) S 0}

open Iteration
abbrev planeDim : (2:ℕ) = 2 ∨ (2:ℕ) = 3 := Or.inl rfl

def StrongGap (D : Domain 2) (G : Background 2) (S : Set (Point 2)) (s t : ℝ) : Prop :=
  ∃ d : ℕ, ∃ L ε : ℝ, 0 ≤ L ∧ 0 < ε ∧ ∀ {a h B δ : ℝ},
    s ≤ a → a+h ≤ t → h ∈ Ioc 0 1 → B ∈ Icc 0 1 →
    δ ∈ Ioc 0 1 → δ ≤ ε → B*δ⁻¹^9 ≤ 1 →
    ∀ {W : Fin 4 → Wave D (Ioo a (a+3*h/4)) S 0}
      {f : Fin 2 → Smooth (SpaceTime 2)} {p : Smooth (SpaceTime 2)},
    PlanarData W f p d B →
    ∀ {x : D.VGraph} {w : ℝ → D.VGraph} {e : D.Path}
      {Q : Strong.Force D.Velocity a (a+h)},
    ‖x‖ ≤ B^2 →
    let hf := oscillating_continuous tones δ W f p
    ‖body D hf a (a+h)‖ ≤ 1 →
    Perturbation planeDim (G.forward D) a (a+h) x (bodySlice D hf) w e Q
      (max ‖x‖ ‖body D hf a (a+h)‖) →
    Propagates w (bodySlice D hf) a (a+h) →
      (∀ τ ∈ Ioo a (a+3*h/4),
        ‖D.massInclusion (w τ)-modes (freq tones δ) (wavePath W) τ‖ ≤ gap B δ L * h⁻¹) ∧
      (∀ τ ∈ Ioo (a+3*h/4) (a+7*h/8), ‖w τ‖ ≤ gap B δ L * h⁻¹)

def multiplier (D : Domain 2) (m : ℕ) : ℝ :=
  4 * controlCoeff m * (1 + √(D.bulk.real univ))

theorem multiplier_nonneg (D : Domain 2) (m : ℕ) : 0 ≤ multiplier D m := by
  unfold multiplier controlCoeff
  positivity

theorem PlanarData.control (hw : PlanarData W f p d B) (hk : k+2 ≤ d)
    (hh : h ∈ Ioc 0 1) (hd : δ ∈ Ioc 0 1) (hb : B ∈ Icc 0 1)
    {H : ℝ} (hH : multiplier D k * B * δ⁻¹^(2*(k+2)) ≤ H) :
    Full k (scalarBody tones W δ f p).val H ∧
      4 * ‖body D (oscillating_continuous tones δ W f p) a (a+h)‖ ≤ H := by
  have h₀ := hh.1
  have h₁ := hd.1
  have h₂ := hb.1
  have hs := hw.scalar_bound hk hd hb
  have hC : 0 ≤ controlCoeff k := by unfold controlCoeff; positivity
  have hm : 0 ≤ controlCoeff k * B * δ⁻¹^(2*(k+2)) := by positivity
  have hi : ‖axis (0 : Fin 2)‖ = 1 := by simp [axis]
  have hL := scalar_le D hi (ζ := (scalarBody tones W δ f p).val)
    (oscillating_continuous tones δ W f p) (by linarith : a ≤ a+h) hm
    (fun z _ => (hs z).base)
  rw [add_sub_cancel_left] at hL
  have ht := mul_le_of_le_one_right (mul_nonneg hm (sqrt_nonneg (D.bulk.real univ)))
    (sqrt_le_one.mpr hh.2)
  unfold multiplier at hH
  have hj : 4 * ‖body D (oscillating_continuous tones δ W f p) a (a+h)‖ ≤
      4 * (controlCoeff k * B * δ⁻¹^(2*(k+2)) * √(D.bulk.real univ)) :=
    mul_le_mul_of_nonneg_left (hL.trans ht) (by norm_num)
  exact ⟨hs.mono (by linarith only [hH,hm,mul_nonneg hm (sqrt_nonneg (D.bulk.real univ))]),
    hj.trans (by linarith only [hH,hm])⟩

end Smoothing
end NavierStokes.Linear
