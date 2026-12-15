module

public import NavierStokes.Three.Angles
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Mean removal with sine and cosine at a common exterior frequency. -/

@[expose] public section

open Set Filter MeasureTheory
open scoped RealInnerProductSpace Distributions ContDiff
noncomputable section

namespace NavierStokes.Three

open Domain Stress.External.Rigid

variable {D : Domain 3} {Q : Set (Point 3)} {ι J : Type}

open Linear Linear.Smoothing Real

variable {a b δ A B : ℝ} {k : ℕ}

variable {ν θ : ι → ℝ} {f : ℝ → ℝ}

def pulseAt (ν θ : ι → ℝ) (i : ι) (t : ℝ) := cos (ν i*t+θ i)

theorem product [DecidableEq ι] (hab : a ≤ b) (hl : b-a ≤ 1)
    (hs : Phases ν θ δ) (hB : 0 ≤ B) (i j : ι) (hf : Amplitude a b k B f) :
    Captured a b (fun t => f t * (pulseAt ν θ i t * pulseAt ν θ j t -
      if i = j then 1/2 else 0)) (δ^(2*k) * B) := by
  have hp : 1 ≤ |ν i + ν j| * δ^2 := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _))
    rw [add_mul]
    linarith only [hs.positive i,hs.positive j]
  have hu := Captured.cos hab hl hp hB (θ i+θ j) hf.smooth hf.support hf.bound
  have htr (t : ℝ) : pulseAt ν θ i t * pulseAt ν θ j t =
      (cos ((ν i+ν j)*t+(θ i+θ j)) + cos ((ν i-ν j)*t+(θ i-θ j))) / 2 := by
    rw [show (ν i+ν j)*t+(θ i+θ j) = (ν i*t+θ i)+(ν j*t+θ j) by ring,
      show (ν i-ν j)*t+(θ i-θ j) = (ν i*t+θ i)-(ν j*t+θ j) by ring,
      cos_add,cos_sub,pulseAt,pulseAt]
    ring
  by_cases he : ν i = ν j
  · have hz : cos (θ i-θ j) = if i = j then 1 else 0 := by
      split
      · subst j; simp
      · exact hs.quadrature i j he ‹_›
    have hn : 0 ≤ δ^(2*k)*B := by rw [pow_mul]; positivity
    refine ((hu.mul (1/2)).mono (mul_le_of_le_one_left hn (by norm_num))).congr ?_
    intro t _
    rw [htr,sub_eq_zero.mpr he,zero_mul,zero_add,hz]
    split <;> ring
  have hv := Captured.cos hab hl (hs.gap i j he) hB (θ i-θ j) hf.smooth hf.support hf.bound
  refine (((hu.add hv).mul (1/2)).mono (by rw [abs_of_pos (by norm_num : 0 < (1:ℝ)/2)];
                                            linarith)).congr ?_
  intro t _
  rw [htr,ite_eq_right (fun h => he (congrArg ν h))]
  ring

variable [Fintype ι]

def family [DecidableEq ι] (ν θ : ι → ℝ) (P H : ι → ℝ → ℝ)
    (Q : ι → ι → ℝ → ℝ) (t : ℝ) :=
  (∑ i, (P i t * pulseAt ν θ i t - ν i * (H i t * sin (ν i*t + θ i)))) +
    ∑ i, ∑ j, Q i j t * (pulseAt ν θ i t * pulseAt ν θ j t - if i = j then 1/2 else 0)

theorem family_bound [DecidableEq ι] (hab : a ≤ b) (hl : b-a ≤ 1) (hν : Phases ν θ δ)
    (hA : 0 ≤ A) (hB : 0 ≤ B) {P H : ι → ℝ → ℝ} {Q : ι → ι → ℝ → ℝ}
    (hp : ∀ i, Amplitude a b k A (P i)) (hh : ∀ i, Amplitude a b (k+1) A (H i))
    (hq : ∀ i j, Amplitude a b 1 B (Q i j)) :
    Captured a b (family ν θ P H Q)
      (2 * Fintype.card ι * δ^(2*k) * A + (Fintype.card ι : ℝ)^2 * δ^2 * B) := by
  have h₁ (i : ι) : Captured a b
      (fun t => P i t * pulseAt ν θ i t - ν i * (H i t * sin (ν i*t + θ i)))
      (δ^(2*k)*A+δ^(2*k)*A) := by
    have hs := (hν.positive i).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _))
    have h := Captured.cos hab hl hs hA (θ i) (hp i).smooth (hp i).support (hp i).bound
    have g := Captured.speed hab hl hs hA (θ i + π/2)
      (hh i).smooth (hh i).support (hh i).bound
    refine (h.add g).congr fun t _ => ?_
    rw [← add_assoc,cos_add_pi_div_two,pulseAt]
    ring
  have h₂ (i j : ι) := product hab hl hν hB i j (hq i j)
  have h := (Captured.sum Finset.univ (fun i _ => h₁ i)).add
    (Captured.sum Finset.univ (fun i _ => Captured.sum Finset.univ (fun j _ => h₂ i j)))
  refine h.mono ?_
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one]
  exact le_of_eq (by ring)

end NavierStokes.Three
