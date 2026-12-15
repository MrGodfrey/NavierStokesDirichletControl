module

public import NavierStokes.Layers.FourierIntegral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # The two mean slip moments of §4.3 -/

@[expose] public section
noncomputable section

open Set MeasureTheory Complex
open scoped ComplexConjugate

namespace NavierStokes.Layers

variable {n : ℕ}

def wallFactor (n : ℕ) (z : ℝ) := 1 - damp (root n) z

def wallSlope (n : ℕ) (z : ℝ) := root n * damp (root n) z

def wallPrimitive (n : ℕ) (z : ℝ) := z - wallFactor n z / root n

theorem wallFactor_deriv (n : ℕ) (z : ℝ) : HasDerivAt (wallFactor n) (wallSlope n z) z := by
  have h := (damp_deriv (root n) z).const_sub (1:ℂ)
  rw [neg_mul,neg_neg] at h
  exact h

theorem wallPrimitive_deriv (hn : 0 < n) (z : ℝ) :
    HasDerivAt (wallPrimitive n) (wallFactor n z) z := by
  have h := (hasDerivAt_id' z).ofReal_comp.sub ((wallFactor_deriv n z).div_const (root n))
  rw [ofReal_one,wallSlope,mul_div_cancel_left₀ _ (root_ne hn)] at h
  exact h

def advMean (n : ℕ) (z : ℝ) :=
  (1/2:ℝ) * ((wallFactor n z * conj (wallFactor n z)).re - 1)

def normalMean (n : ℕ) (z : ℝ) :=
  -(1/2:ℝ) * (wallPrimitive n z * conj (wallSlope n z)).re

theorem advMoment (hn : 0 < n) :
    Integrates (fun z => z * advMean n z) (1 / (4*n)) := by
  have h := root_pos hn
  have hc : 0 < (conj (root n)).re := h
  have hs : 0 < (root n + conj (root n)).re := add_pos h hc
  rw [← first_coefficient hn]
  apply (((((Integrates.atom1 h).neg.sub (Integrates.atom1 hc)).add
    (Integrates.atom1 hs)).real).scale (1/2:ℝ)).congr
  intro z
  have he : -atom (root n) 1 z - atom (conj (root n)) 1 z +
      atom (root n + conj (root n)) 1 z =
      z * (wallFactor n z * conj (wallFactor n z) - 1) := by
    simp only [atom,wallFactor,map_sub,map_one,damp_conj,damp_add,pow_one]
    ring
  rw [he,mul_re (z:ℂ),ofReal_re,ofReal_im,sub_re,one_re,advMean]
  ring

theorem normalMoment (hn : 0 < n) :
    Integrates (fun z => z * normalMean n z) (1 / (2*n)) := by
  have h := root_pos hn
  have hc : 0 < (conj (root n)).re := h
  have hs : 0 < (root n + conj (root n)).re := add_pos h hc
  rw [← second_coefficient hn]
  apply ((((Integrates.atom2 hc).scale (conj (root n))).sub
    (((Integrates.atom1 hc).sub (Integrates.atom1 hs)).scale
      (conj (root n)/root n))).real.scale (-(1/2:ℝ))).congr
  intro z
  have he : conj (root n) * atom (conj (root n)) 2 z -
      conj (root n) / root n * (atom (conj (root n)) 1 z -
        atom (root n + conj (root n)) 1 z) =
      z * (wallPrimitive n z * conj (wallSlope n z)) := by
    simp only [atom,wallPrimitive,wallFactor,wallSlope,map_mul,damp_conj,damp_add,pow_one]
    have h₀ := root_ne hn
    field_simp
  rw [he,mul_re (z:ℂ),ofReal_re,ofReal_im,normalMean]
  ring

theorem moments (hn : 0 < n) :
    (∫ z in Ioi 0, z * ((1/2:ℝ) * (‖wallFactor n z‖ ^ 2 - 1))) = (1:ℝ) / (4*n) ∧
    (∫ z in Ioi 0, z * normalMean n z) = (1:ℝ) / (2*n) := by
  refine ⟨?_,(normalMoment hn).eq⟩
  simpa only [advMean,mul_conj,ofReal_re,Complex.normSq_eq_norm_sq] using (advMoment hn).eq

end NavierStokes.Layers
