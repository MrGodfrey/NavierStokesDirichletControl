module

public import NavierStokes.Harmonic.Pulse
public import NavierStokes.Strong.Smoothing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Recover the nonlinear velocity and its free tail

The strong quadratic perturbation estimate costs the square of the
size of the data. The tail is smoothed from a single mass bound. -/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ContDiff RealInnerProductSpace
noncomputable section

namespace NavierStokes.Harmonic

open Domain Linear Linear.Smoothing Stress Stress.Line Stress.Osc Pressure Real
attribute [local instance] Linear.Smoothing.compactCarrier

variable {n : ℕ} {D : Domain n} {G : Background n} {a b t s h B δ K M : ℝ}
    {j : Fin n} {I : Set ℝ} {Q : Set (Point n)} {k : ℕ}

open Strong

def quadCost (M : ℝ) := 2 * exp (2*M^2)

def tailCost (M : ℝ) := 1 + 48 * exp (M^2)

theorem quad_pos (M : ℝ) : 0 < quadCost M := by unfold quadCost; positivity

theorem tail_ge (M : ℝ) : 1 ≤ tailCost M := by
  unfold tailCost
  exact le_add_of_nonneg_right (by positivity)

private theorem free_end {s t X R : ℝ} (hh : h ∈ Ioc 0 1) (ht : t ∈ Ioo (a+3*h/4) (a+7*h/8))
    (hs : s = a+2*h/3) (hx : 0 ≤ X) (hr : X ≤ R) :
    4 * exp (M^2*(t-s)/2) * X / √(t-s) ≤ tailCost M * R * h⁻¹ := by
  have h₀ := hh.1
  have h₁ := hh.2
  have h₂ : h/12 ≤ t-s := by linarith [ht.1]
  have h₃ : t-s ≤ 1 := by linarith [ht.2]
  have h₄ : h/12 ≤ √(t-s) :=
    h₂.trans (le_sqrt_of_sq_le (by nlinarith only [h₂,h₃,h₀]))
  have h₅ : exp (M^2*(t-s)/2) ≤ exp (M^2) := by
    apply exp_le_exp.mpr
    linarith only [mul_le_of_le_one_right (sq_nonneg M) h₃,sq_nonneg M]
  have h₆ : 0 ≤ R := hx.trans hr
  calc
    _ ≤ 4 * exp (M^2) * R / (h/12) := by gcongr
    _ = 48 * exp (M^2) * R * h⁻¹ := by field_simp; ring
    _ ≤ tailCost M * R * h⁻¹ := by unfold tailCost; gcongr; linarith

variable {hd : n = 2 ∨ n = 3} {x : D.VGraph} {w : ℝ → D.VGraph} {e U f : D.Path}
    {q : Strong.Force D.Velocity a (a+h)} {m L : ℝ}

theorem nonlinear (hh : h ∈ Ioc 0 1)
    (st : Setting (V := D.VGraph) (H := D.Velocity) D.massInclusion (G.forward D) a (a+h) M)
    (he : Close (V := D.VGraph) (H := D.Velocity) D.massInclusion (G.forward D) a (a+h) x f U K)
    (hp : Perturbation hd (G.forward D) a (a+h) x f w e q m)
    (hg : Propagates w f a (a+h))
    (hf : ∀ᵐ τ ∂timeMeasure (a+2*h/3) (a+h), f τ = 0)
    (hz : U (a+2*h/3) = 0) (hl : tailCost M * (quadCost M * m^2 + K) ≤ L) :
    (∀ τ ∈ Ioo a (a+3*h/4), ‖D.massInclusion (w τ)-U τ‖ ≤ L*h⁻¹) ∧
    (∀ τ ∈ Ioo (a+3*h/4) (a+7*h/8), ‖w τ‖ ≤ L*h⁻¹) := by
  obtain ⟨u,r,hu,hs⟩ := he
  have h₀ := hh.1
  have hw : 2 * weight a M (a+h) ≤ quadCost M := by
    unfold weight quadCost
    rw [add_sub_cancel_left]
    exact mul_le_mul_of_nonneg_left
      (exp_le_exp.mpr (mul_le_of_le_one_right (by positivity) hh.2)) (by norm_num)
  have hm (τ) (hτ : τ ∈ Icc a (a+h)) :
      ‖D.massInclusion (w τ)-U τ‖ ≤ quadCost M * m^2 + K := by
    have hv := (D.VEmbed_norm_le (w τ-u τ)).trans
      ((hp.error_bound hu st.drift.bounded hτ).trans
        (mul_le_mul_of_nonneg_right hw (sq_nonneg _)))
    rw [map_sub] at hv
    exact (norm_sub_le_norm_sub_add_norm_sub _ (D.massInclusion (u τ)) _).trans
      (add_le_add hv (hs τ hτ))
  constructor
  · intro τ hτ
    have h₁ := hm τ ⟨hτ.1.le,by linarith [hτ.2]⟩
    have h₂ := (norm_nonneg _).trans h₁
    have h₃ := (le_mul_of_one_le_left h₂ (tail_ge M)).trans hl
    exact h₁.trans (h₃.trans (le_mul_of_one_le_right (h₂.trans h₃) ((one_le_inv₀ h₀).mpr hh.2)))
  · intro τ hτ
    have ha : a ≤ a+2*h/3 := by linarith
    have hb : a+2*h/3 ≤ a+h := by linarith
    have ht : τ ≤ a+h := by linarith [hτ.2]
    have hj := hm _ ⟨ha,hb⟩
    rw [hz,sub_zero] at hj
    have hs' := hp.smoothing hg ha (show a+2*h/3 < τ by linarith [hτ.1]) ht
      ((st.drift.restrict ha ht).bounded) (ae_mono (timeMeasure_mono le_rfl ht) hf)
    exact hs'.trans ((free_end hh hτ rfl (norm_nonneg _) hj).trans
      (mul_le_mul_of_nonneg_right hl (by positivity)))

end NavierStokes.Harmonic
