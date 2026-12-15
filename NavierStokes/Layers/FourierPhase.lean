module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Real periodic waves, their primitives, and exact product means -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Complex
open scoped ContDiff Topology ComplexConjugate Real

namespace NavierStokes.Layers

def phase (n : ℤ) (θ : ℝ) := Complex.exp (n * Complex.I * θ)

def wave (n : ℤ) (u : ℂ) (θ : ℝ) := (u * phase n θ).re

def avg (f : ℝ → ℝ) := (∫ θ in (0:ℝ)..2*π, f θ) / (2*π)

variable {f g : ℝ → ℝ} {m n : ℤ}

theorem avg_add (hf : Continuous f) (hg : Continuous g) :
    avg (fun θ => f θ + g θ) = avg f + avg g := by
  rw [avg,intervalIntegral.integral_add (hf.intervalIntegrable _ _)
    (hg.intervalIntegrable _ _),add_div]
  rfl

theorem avg_sub (hf : Continuous f) (hg : Continuous g) :
    avg (fun θ => f θ - g θ) = avg f - avg g := by
  rw [avg,intervalIntegral.integral_sub (hf.intervalIntegrable _ _)
    (hg.intervalIntegrable _ _),sub_div]
  rfl

theorem avg_mul (a : ℝ) (f : ℝ → ℝ) : avg (fun θ => a * f θ) = a * avg f := by
  rw [avg,avg,intervalIntegral.integral_const_mul,mul_div_assoc]

theorem avg_sum {ι : Type*} (s : Finset ι) {F : ι → ℝ → ℝ} (h : ∀ i ∈ s, Continuous (F i)) :
    avg (fun θ => ∑ i ∈ s, F i θ) = ∑ i ∈ s, avg (F i) := by
  rw [avg,intervalIntegral.integral_finsetSum (fun i hi => (h i hi).intervalIntegrable _ _),
    Finset.sum_div]
  rfl

@[simp] theorem avg_const (a : ℝ) : avg (fun _ => a) = a := by
  rw [avg,intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_div_cancel_left₀]
  exact mul_ne_zero two_ne_zero Real.pi_pos.ne'

theorem phase_add (n m : ℤ) (θ : ℝ) : phase (n+m) θ = phase n θ * phase m θ := by
  simp only [phase,Int.cast_add,add_mul,Complex.exp_add]

theorem phase_neg (n : ℤ) (θ : ℝ) : phase (-n) θ = conj (phase n θ) := by
  rw [phase,phase,← Complex.exp_conj]
  simp only [map_mul,map_intCast,Complex.conj_I,Complex.conj_ofReal,Int.cast_neg,
    neg_mul,mul_neg]

theorem phase_period (n : ℤ) : Function.Periodic (phase n) (2*π) := by
  intro θ
  have he : phase n (2*π) = 1 := by
    unfold phase
    push_cast
    rw [show (n:ℂ) * I * (2*(π:ℂ)) = n * (2*π*I) by ring,Complex.exp_int_mul_two_pi_mul_I]
  unfold phase at *
  rw [Complex.ofReal_add,mul_add,Complex.exp_add,he,mul_one]

theorem wave_period (n : ℤ) (u : ℂ) : Function.Periodic (wave n u) (2*π) := by
  intro θ
  rw [wave,wave,phase_period n θ]

theorem wave_deriv (n : ℤ) (u : ℂ) (θ : ℝ) :
    HasDerivAt (wave n u) (wave n (u * (n * I)) θ) θ := by
  have hd := ((((hasDerivAt_id' (θ:ℂ)).const_mul ((n:ℂ) * I)).cexp).const_mul u).real_of_complex
  rw [wave,phase,mul_right_comm,mul_assoc,mul_comm (Complex.exp _)]
  simp only [mul_one,mul_comm (Complex.exp _)] at hd
  exact hd

theorem wave_continuous (n : ℤ) (u : ℂ) : Continuous (wave n u) :=
  continuous_iff_continuousAt.mpr fun θ => (wave_deriv n u θ).continuousAt

theorem avg_wave_ne (hn : n ≠ 0) (u : ℂ) : avg (wave n u) = 0 := by
  have h : (n:ℂ) * I ≠ 0 := mul_ne_zero (Int.cast_ne_zero.mpr hn) Complex.I_ne_zero
  let v := u / (n*I)
  have hd (θ) : HasDerivAt (wave n v) (wave n u θ) θ := by
    simpa only [v,div_mul_cancel₀ _ h] using wave_deriv n v θ
  rw [avg,intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hd θ)
    ((wave_continuous n u).intervalIntegrable _ _)]
  have hp := wave_period n v 0
  rw [zero_add] at hp
  rw [hp,sub_self,zero_div]

theorem avg_wave (n : ℤ) (u : ℂ) : avg (wave n u) = if n = 0 then u.re else 0 := by
  split
  · subst n
    rw [show wave 0 u = fun _ => u.re by funext θ; simp [wave,phase],avg_const]
  exact avg_wave_ne ‹_› u

theorem wave_mul (n m : ℤ) (u v : ℂ) (θ : ℝ) :
    wave n u θ * wave m v θ =
      (1/2:ℝ) * (wave (n+m) (u*v) θ + wave (n-m) (u*conj v) θ) := by
  have ha : u*v*phase (n+m) θ = (u*phase n θ)*(v*phase m θ) := by
    rw [phase_add]; ring
  have hb : u*conj v*phase (n-m) θ = (u*phase n θ)*conj (v*phase m θ) := by
    rw [sub_eq_add_neg,phase_add,phase_neg,map_mul]; ring
  unfold wave
  rw [ha,hb]
  simp only [Complex.mul_re,Complex.conj_re,Complex.conj_im,Complex.mul_im]
  ring

theorem avg_wave_mul (hn : 0 < n) (hm : 0 < m) (u v : ℂ) :
    avg (fun θ => wave n u θ * wave m v θ) =
      if n = m then (1/2:ℝ) * (u * conj v).re else 0 := by
  simp_rw [wave_mul]
  rw [avg_mul,avg_add (wave_continuous _ _) (wave_continuous _ _),
    avg_wave_ne (add_pos hn hm).ne',avg_wave,zero_add]
  by_cases h : n = m <;> simp [sub_eq_zero,h]

end NavierStokes.Layers
