module

public import NavierStokes.Three.Control
public import NavierStokes.Three.Cost
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

open Set Filter MeasureTheory
open scoped RealInnerProductSpace Distributions ContDiff
noncomputable section

namespace NavierStokes.Three

open Domain Stress.External.Rigid

variable {D : Domain 3} {Q : Set (Point 3)} {ι J : Type}

open Linear Linear.Smoothing Real

variable {a b δ A B : ℝ} {k : ℕ}



open Stress.Smooth
variable {I I' : Set ℝ} {r R h C : ℝ}


open Iteration Iteration.Mode
variable {N m : ℕ} {c T ε L : ℝ}
def level3 (m : ℕ) : ℕ := 2*m+6

def pulse3 (m : ℕ) : ℕ := spatial.count (level3 m)+1

theorem pulse3_ge (m : ℕ) : m ≤ pulse3 m := by
  simp only [pulse3,level3,count]
  omega

theorem amp_size3 (m N : ℕ) (c T h r : ℝ) (hr : 0 < r) :
    spatial.amp (level3 m) N c T h r =
      size T N h r (spatial.sigma (level3 m) N c h r) / √(spatial.delta (level3 m) r) := by
  have hδ : 0 ≤ spatial.delta (level3 m) r := Real.rpow_nonneg (by positivity) _
  simp [Iteration.Mode.amp,size,Real.sqrt_div' _ hδ]
  ring

theorem pulse_estimate (m N : ℕ) (hc : 0 < c) (T : ℝ) {i : ℕ}
    (hi : i ≤ 9*level3 m+8) :
    Estimate (1/8) (fun h r =>
      spatial.amp (level3 m) N c T h r * (spatial.delta (level3 m) r)⁻¹^i) := by
  have H := (spatial.amp_est (level3 m) N hc T).mul
    (spatial.delta_est (level3 m) (-(i:ℝ)))
  have hc₀ := spatial.cost (level3 m) N
  have h₁ : (i:ℝ) ≤ spatial.loss (level3 m) := by
    simp only [Iteration.Mode.loss]
    exact_mod_cast hi
  have h₀ := H.weaken (b := 1/8) (by
    linarith only [hc₀,spatial.threshold_ge,
      mul_le_mul_of_nonneg_right h₁ (spatial.alpha_pos (level3 m)).le])
  refine h₀.congr ?_
  intro h r _ _ hr _
  rw [Real.rpow_neg (by unfold delta; positivity),Real.rpow_natCast,inv_pow]

theorem sigma_range3 (m N : ℕ) (hc : c ∈ Ioc 0 1) (hh : h ∈ Ioc 0 1)
    (hr : r ∈ Ioo 0 1) :
    spatial.sigma (level3 m) N c h r ∈ Ioc 0 (c*h) ∧ c*h ≤ h := by
  have h₁ := hh.1
  have h₂ := hc.1
  have h₃ := hr.1
  unfold Iteration.Mode.sigma
  exact ⟨⟨by positivity,mul_le_of_le_one_right (by positivity)
    (rpow_le_one h₃.le hr.2.le (spatial.q_pos _ _).le)⟩,mul_le_of_le_one_left h₁.le hc.2⟩

theorem amp_sq3 (m N : ℕ) (hc : c ∈ Ioc 0 1) (hT : 1 ≤ T) (hh : h ∈ Ioc 0 1)
    (hr : r ∈ Ioo 0 1) : r ≤ spatial.amp (level3 m) N c T h r ^ 2 := by
  obtain ⟨⟨hs,hσ⟩,hh'⟩ := sigma_range3 m N hc hh hr
  have he : 1 ≤ exp (T*(h⁻¹)^4) := one_le_exp
    (mul_nonneg (zero_le_one.trans hT) (by positivity))
  have hm := one_le_pow₀ ((one_le_inv₀ hs).mpr (hσ.trans (hh'.trans hh.2))) (n := N)
  rw [amp_size3 _ _ _ _ _ _ hr.1,size]
  have hd : spatial.delta (level3 m) r ∈ Ioc 0 1 := ⟨rpow_pos_of_pos hr.1 _,
    rpow_le_one hr.1.le hr.2.le (spatial.alpha_pos _).le⟩
  have hu := sqrt_le_one.mpr hd.2
  have hp := sqrt_pos_of_pos hd.1
  refine (sqrt_le_iff.mp ?_).2
  refine le_trans ?_ (le_div_self (by positivity) hp hu)
  exact ((le_mul_of_one_le_left (sqrt_nonneg r) he).trans
    (le_mul_of_one_le_right (by positivity) hm))


theorem joint {P H : ℝ} (m : ℕ) (hd : δ ∈ Ioc 0 1) (hp : 1 ≤ P)
    (hb : 0 ≤ B) (hh : H ≤ 1)
    (hx : P^2 * (B*δ⁻¹^(2*Three.loss m+2)) ≤ H) :
    B ∈ Icc 0 1 ∧ B*δ⁻¹^18 ≤ 1 ∧ P*B*δ⁻¹^Three.loss m ≤ H ∧
    (P*B*δ⁻¹^Three.loss m)^2 ≤ B*δ*√δ := by
  have hz := hd.1
  have hi := (one_le_inv₀ hz).mpr hd.2
  have h1 : P*B*δ⁻¹^Three.loss m ≤ H := by
    rw [mul_assoc]
    exact (mul_le_mul (le_self_pow₀ hp (by decide)) (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hi (by omega)) hb) (by positivity) (sq_nonneg _)).trans hx
  have h2 : B*δ⁻¹^18 ≤ 1 := by
    exact ((mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hi
      (show 18 ≤ 2*Three.loss m+2 by unfold Three.loss;omega)) hb).trans
      (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hp))).trans (hx.trans hh)
  refine ⟨⟨hb,(le_mul_of_one_le_right hb (one_le_pow₀ hi)).trans h2⟩,h2,h1,?_⟩
  have he : P^2 * B * (δ⁻¹^Three.loss m)^2 ≤ δ^2 := by
    rw [pow_add, mul_comm 2 (Three.loss m),pow_mul, inv_pow δ 2,
      ← mul_assoc,← mul_assoc,← div_eq_mul_inv] at hx
    simpa using (div_le_iff₀ (by positivity : 0 < δ^2)).mp (hx.trans hh)
  rw [show (P*B*δ⁻¹^Three.loss m)^2 = B*(P^2 * B * (δ⁻¹^Three.loss m)^2) by ring]
  have hl : δ ≤ √δ := by
    exact (Real.le_sqrt hz.le hz.le).mpr (pow_le_of_le_one hz.le hd.2 (by decide))
  exact (mul_le_mul_of_nonneg_left he hb).trans (by
    rw [sq,← mul_assoc];exact mul_le_mul_of_nonneg_left hl (by positivity))


theorem spatial_budget (Y : Factors) (D : Domain 3) (q m N : ℕ) (hc : c ∈ Ioc 0 1)
    (hT : 1 ≤ T) (J : ℝ) (hL : 0 ≤ L) (hε : 0 < ε) (ha : 1 ≤ A) (hC : 1 ≤ C) :
    ∃ X : ℝ, 1 ≤ X ∧ ∀ h r : ℝ, h ∈ Ioc 0 1 → r ∈ Ioo 0 1 → gain X h r (1/8) ≤ 1 →
      let b := spatial.amp (level3 m) N c T h r
      let δ := spatial.delta (level3 m) r
      let σ := spatial.sigma (level3 m) N c h r
      let H := gain X h r (1/8)
      let R := price D q m A C * b * δ⁻¹^Three.loss m
      δ ∈ Ioc 0 1 ∧ δ ≤ ε ∧ σ ∈ Ioc 0 (c*h) ∧ c*h ≤ h ∧ b ∈ Icc 0 1 ∧
      b*δ⁻¹^18 ≤ 1 ∧ r ≤ b^2 ∧ 4*r ≤ H ∧ R ≤ H ∧ R^2 ≤ b*δ*√δ ∧
      Y.cost D q (pulse3 m) C L h δ b (exp (J*(h⁻¹)^4)*r) σ ≤
        gain X h r (1 + spatial.p (level3 m) N) := by
  have hδ : Estimate (spatial.alpha (level3 m)) (fun _ r => spatial.delta (level3 m) r) :=
    Estimate.power _
  obtain ⟨C₀,h₀,H₀⟩ := hδ.small (spatial.alpha_pos _) hε
  obtain ⟨C₁,_,H₁⟩ := ((pulse_estimate m N hc.1 T (i := 2*Three.loss m+2)
    (by unfold level3 Three.loss;omega)).scale_left (sq_nonneg (price D q m A C))).uniform
  obtain ⟨C₂,_,H₂⟩ := ((Estimate.radius.scale_left (by norm_num : (0:ℝ) ≤ 4)).weaken
    (by norm_num : (1:ℝ)/8 ≤ 1)).uniform
  obtain ⟨C₃,_,H₃⟩ := (Y.estimate D q (level3 m) N hc.1 hC hL T J).uniform
  let X := max C₀ (max C₁ (max C₂ C₃))
  refine ⟨X,h₀.trans (le_max_left _ _),?_⟩
  intro h r hh hr hg
  have hd : spatial.delta (level3 m) r ∈ Ioc 0 1 := ⟨rpow_pos_of_pos hr.1 _,
    rpow_le_one hr.1.le hr.2.le (spatial.alpha_pos _).le⟩
  obtain ⟨hs,hs'⟩ := sigma_range3 m N hc hh hr
  have hb : 0 ≤ spatial.amp (level3 m) N c T h r := by
    rw [amp_size3 _ _ _ _ _ _ hr.1]
    exact div_nonneg (size_pos hr.1 hs.1 _ _ _).le (sqrt_nonneg _)
  obtain ⟨hB,h1,h2,h3⟩ := joint m hd (price_large ha hC) hb hg
    (H₁ X (by unfold X;simp) h r hh.1 hh.2 hr.1 hr.2)
  exact ⟨hd,H₀ X (le_max_left _ _) h r hh.1 hh.2 hr.1 hr.2 hg,hs,hs',hB,h1,
    amp_sq3 m N hc hT hh hr,H₂ X (by unfold X;simp) h r hh.1 hh.2 hr.1 hr.2,h2,h3,
    H₃ X (by unfold X;simp) h r hh.1 hh.2 hr.1 hr.2⟩


end NavierStokes.Three
