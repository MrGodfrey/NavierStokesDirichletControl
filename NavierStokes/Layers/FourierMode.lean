module

public import NavierStokes.Layers.FourierInverse
public import NavierStokes.Layers.FourierPair
import Mathlib.Tactic.Ring

/-! # Scalar Fourier modes of the half-line heat equation -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Complex
open scoped ContDiff Topology ComplexConjugate

namespace NavierStokes.Layers

def pole (n : ℤ) := if 0 ≤ n then root n.toNat else conj (root (-n).toNat)

theorem pole_pos {n : ℤ} (h : n ≠ 0) : 0 < (pole n).re := by
  unfold pole
  split
  · exact root_pos (by omega)
  · rw [conj_re]
    exact root_pos (by omega)

theorem pole_sq (n : ℤ) : pole n ^ 2 = n * I := by
  unfold pole
  split
  · rw [root_sq,← Int.cast_natCast,Int.toNat_of_nonneg (by assumption)]
  · rw [root_conj_sq,← Int.cast_natCast,Int.toNat_of_nonneg (by omega),Int.cast_neg,neg_mul,neg_neg]

def mode (n : ℤ) (f : ℝ → ℂ) (z θ : ℝ) := wave n (f z) θ

def heat (f : ℝ → ℝ → ℝ) (z θ : ℝ) := deriv (f z) θ -
  deriv (deriv (fun s => f s θ)) z

variable {f g : ℝ → ℂ} {n : ℤ}

theorem mode_deriv (n : ℤ) (hf : Damped f) (θ : ℝ) :
    deriv (fun z => mode n f z θ) = fun z => mode n (deriv f) z θ := by
  funext z
  exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt z
    ((hf.smooth.differentiable (by simp) z).hasDerivAt.mul_const (phase n θ))).deriv

theorem mode_heat (n : ℤ) (hg : Damped g)
    (he : ∀ z, HasDerivAt (deriv g) (pole n^2 * g z + f z) z) (z θ : ℝ) :
    heat (mode n g) z θ = -mode n f z θ := by
  rw [heat,mode_deriv n hg,mode_deriv n hg.derivative]
  change deriv (wave n (g z)) θ - wave n (deriv (deriv g) z) θ = _
  rw [(wave_deriv n (g z) θ).deriv,(he z).deriv,pole_sq,mode,wave,wave,wave,
    ← Complex.sub_re,← Complex.neg_re]
  congr 1
  ring

theorem Damped.first_of_second (hg : Damped g) (hf : Damped f)
    (he : ∀ z, HasDerivAt (deriv g) (f z) z) :
    Integrates (fun z : ℝ => (z:ℂ) * f z) (g 0) := by
  let w (z : ℝ) := z * deriv g z - g z
  have hw : Damped w := hg.derivative.times_z.sub hg
  have hd (z : ℝ) : HasDerivAt w ((z:ℂ) * f z) z := by
    have h := ((hasDerivAt_id' z).ofReal_comp.mul (he z)).sub
      (hg.smooth.differentiable (by simp) z).hasDerivAt
    simp only [ofReal_one,one_mul,add_sub_cancel_left] at h
    exact h
  refine ⟨hf.times_z.integrable,?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun z _ => hd z) hf.times_z.integrable hw.decay]
  simp [w]

theorem mode_moment (n : ℤ) (hg : Damped g) (hf : Damped f)
    (he : ∀ z, HasDerivAt (deriv g) (pole n^2 * g z + f z) z) :
    Moment (mode n f) (avg (mode n g 0)) := by
  refine ⟨fun z => wave_continuous n (f z),?_⟩
  unfold mode
  simp_rw [avg_wave]
  by_cases hn : n = 0
  · subst n
    simp only [ite_true]
    have h := hg.first_of_second hf (by simpa only [pole_sq,Int.cast_zero,zero_mul,zero_add] using he)
    apply h.real.congr
    intro z
    simp [mul_re]
  · simp only [hn,ite_false,mul_zero]
    exact Integrates.zero

theorem homogeneous_mode {n : ℤ} (hn : n ≠ 0) (u : ℂ) :
    ∃ g, Damped g ∧ g 0 = u ∧ ∀ z θ, heat (mode n g) z θ = 0 := by
  let μ := pole n
  let g := fun z => u * damp μ z
  have hg : Damped g := .scale _ (.damped (pole_pos hn))
  refine ⟨g,hg,by simp [g],?_⟩
  have hd : deriv g = fun z => u * (-μ * damp μ z) :=
    funext fun z => ((damp_deriv μ z).const_mul u).deriv
  have he (z) : HasDerivAt (deriv g) (pole n^2 * g z + (0:ℂ)) z := by
    rw [hd]
    convert ((damp_deriv μ z).const_mul (-μ)).const_mul u using 1
    unfold g μ
    ring
  intro z θ
  rw [mode_heat (f := fun _ => 0) n hg he]
  simp [mode,wave]

end NavierStokes.Layers
