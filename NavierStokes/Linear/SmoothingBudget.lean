module

public import NavierStokes.Linear.SmoothingGap
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Joint smallness and gain estimates for the planar parameters -/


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

open Iteration Iteration.Mode
variable {N m : ℕ} {c T ε J L : ℝ}

def order (m : ℕ) : ℕ := m+4

def pulseOrder (m : ℕ) : ℕ := plane.count (order m)

theorem pulseOrder_ge (m : ℕ) : m ≤ pulseOrder m := by
  simp only [pulseOrder,order,count]
  omega

theorem amp_size (m N : ℕ) (c T h r : ℝ) :
    plane.amp (order m) N c T h r =
      size T N h r (plane.sigma (order m) N c h r) := by
  simp [Mode.amp,size]

theorem pulse_estimate (m N : ℕ) (hc : 0 < c) (T : ℝ) {i : ℕ}
    (hi : i ≤ 2*(order m+1)) :
    Estimate (1/8) (fun h r =>
      plane.amp (order m) N c T h r * (plane.delta (order m) r)⁻¹^i) := by
  have H := (plane.amp_est (order m) N hc T).mul
    (plane.delta_est (order m) (-(i:ℝ)))
  have hc₀ := plane.cost (order m) N
  have h₁ : (i:ℝ) ≤ plane.loss (order m) := by
    simp only [loss]
    exact_mod_cast hi
  have h₀ := H.weaken (b := 1/8) (by
    linarith only [hc₀,plane.threshold_ge,
      mul_le_mul_of_nonneg_right h₁ (plane.alpha_pos (order m)).le])
  refine h₀.congr ?_
  intro h r _ _ hr _
  rw [Real.rpow_neg (by unfold delta; positivity),Real.rpow_natCast,inv_pow]

theorem sigma_range (m N : ℕ) (hc : c ∈ Ioc 0 1) (hh : h ∈ Ioc 0 1)
    (hr : r ∈ Ioo 0 1) :
    plane.sigma (order m) N c h r ∈ Ioc 0 (c*h) ∧ c*h ≤ h := by
  have h₁ := hh.1
  have h₂ := hc.1
  have h₃ := hr.1
  unfold Mode.sigma
  exact ⟨⟨by positivity,mul_le_of_le_one_right (by positivity)
    (rpow_le_one h₃.le hr.2.le (plane.q_pos _ _).le)⟩,mul_le_of_le_one_left h₁.le hc.2⟩

theorem amp_sq (m N : ℕ) (hc : c ∈ Ioc 0 1) (hT : 1 ≤ T) (hh : h ∈ Ioc 0 1)
    (hr : r ∈ Ioo 0 1) : r ≤ plane.amp (order m) N c T h r ^ 2 := by
  obtain ⟨⟨hs,hσ⟩,hh'⟩ := sigma_range m N hc hh hr
  have he : 1 ≤ exp (T*(h⁻¹)^4) := one_le_exp
    (mul_nonneg (zero_le_one.trans hT) (by positivity))
  have hm := one_le_pow₀ ((one_le_inv₀ hs).mpr (hσ.trans (hh'.trans hh.2))) (n := N)
  rw [amp_size,size]
  exact (sqrt_le_iff.mp ((le_mul_of_one_le_left (sqrt_nonneg r) he).trans
    (le_mul_of_one_le_right (by positivity) hm))).2

theorem planar_budget (Y : GainFactors) (D : Domain 2) (m N : ℕ) (hc : c ∈ Ioc 0 1)
    (hT : 1 ≤ T) (J : ℝ) (hL : 0 ≤ L) (hε : 0 < ε) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ h r : ℝ, h ∈ Ioc 0 1 → r ∈ Ioo 0 1 → gain C h r (1/8) ≤ 1 →
      let b := plane.amp (order m) N c T h r
      let δ := plane.delta (order m) r
      let σ := plane.sigma (order m) N c h r
      let H := gain C h r (1/8)
      δ ∈ Ioc 0 1 ∧ δ ≤ ε ∧ σ ∈ Ioc 0 (c*h) ∧ c*h ≤ h ∧ b ∈ Icc 0 1 ∧
      b*δ⁻¹^9 ≤ 1 ∧ r ≤ b^2 ∧ 4*r ≤ H ∧ multiplier D m * b * δ⁻¹^(2*(m+2)) ≤ H ∧
      Y.cost D planeDim 4 (pulseOrder m) h δ b b (gap b δ L * h⁻¹)
        (exp (J*(h⁻¹)^4)*r) σ ≤ gain C h r (1 + plane.p (order m) N) := by
  have hδ : Estimate (plane.alpha (order m)) (fun _ r => plane.delta (order m) r) :=
    Estimate.power _
  obtain ⟨C₀,h₀,H₀⟩ := hδ.small (plane.alpha_pos _) hε
  obtain ⟨C₁,_,H₁⟩ := (pulse_estimate m N hc.1 T (i := 9) (by unfold order; omega)).uniform
  obtain ⟨C₂,_,H₂⟩ := ((Estimate.radius.scale_left (by norm_num : (0:ℝ) ≤ 4)).weaken
    (by norm_num : (1:ℝ)/8 ≤ 1)).uniform
  obtain ⟨C₃,_,H₃⟩ := ((pulse_estimate m N hc.1 T (i := 2*(m+2)) (by unfold order; omega)).scale_left
    (multiplier_nonneg D m)).uniform
  obtain ⟨C₄,_,H₄⟩ := (Y.planar D planeDim 4 (order m) N hc.1 T J hL).uniform
  let C := max C₀ (max C₁ (max C₂ (max C₃ C₄)))
  refine ⟨C,h₀.trans (le_max_left _ _),?_⟩
  intro h r hh hr hg
  have hd : plane.delta (order m) r ∈ Ioc 0 1 := ⟨rpow_pos_of_pos hr.1 _,
    rpow_le_one hr.1.le hr.2.le (plane.alpha_pos _).le⟩
  obtain ⟨hs,hs'⟩ := sigma_range m N hc hh hr
  have hb : 0 ≤ plane.amp (order m) N c T h r := by
    rw [amp_size]
    exact (size_pos hr.1 hs.1 _ _ _).le
  have h₁ := (H₁ C (by unfold C; simp) h r hh.1 hh.2 hr.1 hr.2).trans hg
  have hu := one_le_pow₀ ((one_le_inv₀ hd.1).mpr hd.2) (n := 9)
  refine ⟨hd,H₀ C (le_max_left _ _) h r hh.1 hh.2 hr.1 hr.2 hg,hs,hs',
    ⟨hb,(le_mul_of_one_le_right hb hu).trans h₁⟩,h₁,amp_sq m N hc hT hh hr,
    H₂ C (by unfold C; simp) h r hh.1 hh.2 hr.1 hr.2,?_,
    H₄ C (by unfold C; simp) h r hh.1 hh.2 hr.1 hr.2⟩
  rw [mul_assoc]
  exact H₃ C (by unfold C; simp) h r hh.1 hh.2 hr.1 hr.2

end Smoothing
end NavierStokes.Linear
