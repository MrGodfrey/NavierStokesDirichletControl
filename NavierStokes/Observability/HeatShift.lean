module

public import NavierStokes.Observability.HeatRemainder
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# The main coefficient and a shifted multiplier

A positive shift δλ²X makes the gradient term coercive even on the
observation region. The shift costs only δ times the mass weight.
Thus the observation may contain just the function and no gradient.
-/

@[expose] public section

open Set MeasureTheory Filter InnerProductSpace
open scoped ContDiff Topology RealInnerProductSpace

noncomputable section

namespace NavierStokes.Observability.Heat

variable {d : ℕ} {D : Domain d}

variable {η : Point d → ℝ} {l t : ℝ}

/-- Coefficient of the squared unknown in `gain`. -/
def massCoeff (a V h J : Point d → ℝ) (x : Point d) :=
  2 * dot V a x - lap h x + 2 * (h x + lap a x) * V x - J x - 2 * (h x + lap a x)^2

/-- A small positive addition to the auxiliary multiplier. -/
def shifted (η : Point d → ℝ) (δ L s l t : ℝ) (x : Point d) :=
  adjust η L s l t x + δ * L^2 * weight η L s l t x

theorem shifted_regular (hη : ContDiff ℝ ∞ η) (δ L s l : ℝ) :
    Regular (Ioo 0 l) (shifted η δ L s l) :=
  (adjust_regular hη L s l).add ((Regular.const isOpen_Ioo _).mul (weight_regular hη L s l))

theorem massCoeff_eq (hη : ContDiff ℝ ∞ η) (L s : ℝ) (ht : t ∈ Ioo 0 l) (x : Point d) :
    let a := phase η L s l
    let V := potential a
    let w := weight η L s l t x
    let g := dot η η
    massCoeff (a t) (V t) (adjust η L s l t) (dt V t) x =
      2 * L^4 * w^3 * (g x)^2 +
        remainder L w (g x) (lap η x) (dot g η x) (lap g x)
          (q₁ s l t * β L (η x)) (q₁ s l t * numerator L (η x))
          (q₂ s l t * numerator L (η x)) := by
  dsimp only [massCoeff]
  rw [potential_dot hη L s ht,adjust_lap hη,phase_lap hη,
    potential_time hη L s ht,potential_eq hη L s ht]
  unfold adjust remainder
  ring

private theorem lap_add {f g : Point d → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (x : Point d) : lap (fun z => f z + g z) x = lap f x + lap g x := by
  have he : gradient (fun z => f z + g z) = gradient f + gradient g := by
    funext z
    apply ext_inner_right ℝ
    intro u
    rw [inner_gradient_left,fderiv_fun_add (hf.differentiable (by simp) z)
      (hg.differentiable (by simp) z),Pi.add_apply,inner_add_left,
      inner_gradient_left,inner_gradient_left]
    rfl
  rw [lap,he,div_add (grad_smooth hf) (grad_smooth hg)]
  rfl

theorem massCoeff_shift (hη : ContDiff ℝ ∞ η) (δ L s : ℝ) (ht : t ∈ Ioo 0 l) (x : Point d) :
    let a := phase η L s l
    let V := potential a
    let w := weight η L s l t x
    let g := dot η η x
    massCoeff (a t) (V t) (shifted η δ L s l t) (dt V t) x =
      massCoeff (a t) (V t) (adjust η L s l t) (dt V t) x +
      δ * L^2 * w * (-(L*(L*g+lap η x)) + 2*V t x - 4*L*w*(L*g-lap η x) - 2*δ*L^2*w) := by
  have hX := (weight_regular hη L s l).slice ht
  have hd : ContDiff ℝ ∞ (fun z => δ*L^2*weight η L s l t z) := contDiff_const.mul hX
  dsimp only [massCoeff]
  unfold shifted
  rw [lap_add ((adjust_regular hη L s l).slice ht) hd,lap_const_mul hX,weight_lap hη,phase_lap hη]
  simp only [adjust]
  ring

variable {δ L w g k M v : ℝ}

theorem shift_error (hL : 1 ≤ L) (hw : L ≤ w) (hM : 1 ≤ M) (hd : δ ∈ Icc 0 1)
    (hg : g ≤ M) (hk : |k| ≤ M) (hv : -(5 * L^2 * w^2 * M) ≤ v) :
    -(22 * δ * L^4 * w^3 * M) ≤
      δ * L^2 * w * (-(L*(L*g+k)) + 2*v - 4*L*w*(L*g-k) - 2*δ*L^2*w) := by
  have hl := zero_le_one.trans hL
  have hm := zero_le_one.trans hM
  have hw₀ := hl.trans hw
  have h₁ := mul_le_mul_of_nonneg_left hg hl
  have h₂ := le_mul_of_one_le_left hm hL
  have ha : L*g+k ≤ 2*L*M := by linarith only [h₁,h₂,(abs_le.mp hk).2]
  have hb : L*g-k ≤ 2*L*M := by linarith only [h₁,h₂,(abs_le.mp hk).1]
  have hh : L^2*w*M ≤ L^2*w^2*M :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (by nlinarith [hL.trans hw]) (sq_nonneg _)) hm
  have hh' : L^2*M ≤ L^2*w*M :=
    mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (sq_nonneg _) (hL.trans hw)) hm
  have hc : -(22 * L^2*w^2*M) ≤ -(L*(L*g+k)) + 2*v - 4*L*w*(L*g-k) - 2*δ*L^2*w := by
    linarith only [hh,hh',hv,mul_le_mul_of_nonneg_left ha hl,
      mul_le_mul_of_nonneg_left hb (show 0 ≤ 4*L*w by positivity),
      mul_le_mul_of_nonneg_left (hd.2.trans hM) (show 0 ≤ L^2*w by positivity)]
  have hd' := hd.1
  exact le_trans (by ring_nf; exact le_rfl)
    (mul_le_mul_of_nonneg_left hc (show 0 ≤ δ*L^2*w by positivity))

theorem potential_lower {s : ℝ} (hη : ContDiff ℝ ∞ η) (hL : 8 ≤ L)
    (hs : l^4+l^8 ≤ s) (ht : t ∈ Ioo 0 l) (hM : 1 ≤ M)
    {x : Point d} (hx : η x ∈ Icc 0 1) (hg : dot η η x ≤ M) :
    -(5 * L^2 * weight η L s l t x ^ 2 * M) ≤ potential (phase η L s l) t x := by
  rw [potential_eq hη L s ht]
  have hb : |q₁ s l t * numerator L (η x)| ≤ 4 * weight η L s l t x ^ 2 :=
    (weighted_time_bounds hL hx hs ht).2.1
  have hh : 1 ≤ L^2 * M := one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (by linarith)) hM
  linarith only [(abs_le.mp hb).1,
    mul_le_mul_of_nonneg_left hg (mul_nonneg (sq_nonneg L) (sq_nonneg (weight η L s l t x))),
    mul_le_mul_of_nonneg_left hh (sq_nonneg (weight η L s l t x))]

end NavierStokes.Observability.Heat
