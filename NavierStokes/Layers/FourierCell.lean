module

public import NavierStokes.Layers.FourierMode

/-! # Algebra of finite real signals and decaying cells -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Complex
open scoped ContDiff Topology ComplexConjugate Real

namespace NavierStokes.Layers

inductive Trig : (ℝ → ℝ) → Prop
  | basic (n : ℤ) (u : ℂ) : Trig (wave n u)
  | add {f g} : Trig f → Trig g → Trig (fun θ => f θ + g θ)

inductive Cell : (ℝ → ℝ → ℝ) → Prop
  | basic (n : ℤ) {f : ℝ → ℂ} : Damped f → Cell (mode n f)
  | add {f g} : Cell f → Cell g → Cell (fun z θ => f z θ + g z θ)

theorem wave_scale (n : ℤ) (u : ℂ) (a θ : ℝ) :
    a * wave n u θ = wave n (a*u) θ := by
  rw [wave,wave,mul_assoc,mul_re (a:ℂ)]
  simp

namespace Trig

variable {a b : ℝ → ℝ}

theorem const (r : ℝ) : Trig (fun _ => r) := by
  convert basic 0 (r:ℂ) using 1
  funext θ
  simp [wave,phase]

theorem scale (h : Trig a) (r : ℝ) : Trig (fun θ => r*a θ) := by
  induction h with
  | basic n u => simp_rw [wave_scale]; exact basic _ _
  | add _ _ ih ik => simp only [mul_add]; exact ih.add ik

theorem sub (h : Trig a) (k : Trig b) : Trig (fun θ => a θ - b θ) := by
  simpa only [neg_one_mul,sub_eq_add_neg] using h.add (k.scale (-1))

theorem mul (h : Trig a) (k : Trig b) : Trig (fun θ => a θ * b θ) := by
  induction h with
  | basic n u =>
    induction k with
    | basic m v =>
      simp_rw [wave_mul]
      exact ((basic _ _).add (basic _ _)).scale _
    | add _ _ ih ik => simp only [mul_add]; exact ih.add ik
  | add _ _ ih ik => simp only [add_mul]; exact ih.add ik

theorem smooth (h : Trig a) : ContDiff ℝ ∞ a := by
  induction h with
  | basic n u =>
    change ContDiff ℝ ∞ (fun θ => reCLM (u * Complex.exp (n * I * ofRealCLM θ)))
    fun_prop
  | add _ _ ih ik => exact ih.add ik

theorem periodic (h : Trig a) : Function.Periodic a (2*π) := by
  induction h with
  | basic n u => exact wave_period _ _
  | add _ _ ih ik => exact fun θ => by dsimp; rw [ih θ,ik θ]

theorem derivative (h : Trig a) : Trig (deriv a) := by
  induction h with
  | basic n u =>
    rw [show deriv (wave n u) = _ from funext (fun θ => (wave_deriv n u θ).deriv)]
    exact basic _ _
  | @add a b h k ih ik =>
    rw [show deriv (fun θ => a θ + b θ) = _ from funext (fun θ =>
      ((h.smooth.differentiable (by simp) θ).hasDerivAt.add
        (k.smooth.differentiable (by simp) θ).hasDerivAt).deriv)]
    exact ih.add ik

end Trig

namespace Cell

variable {f g : ℝ → ℝ → ℝ} {a : ℝ → ℝ}

theorem zero : Cell (fun _ _ => 0) := by
  convert basic 0 Damped.zero using 1
  funext z θ
  simp [mode,wave]

theorem section_trig (h : Cell f) (z : ℝ) : Trig (f z) := by
  induction h with
  | basic n _ => exact Trig.basic n _
  | add _ _ ih ik => exact ih.add ik

theorem smooth (h : Cell f) : ContDiff ℝ ∞ f.uncurry := by
  induction h with
  | @basic n g hg =>
    have hs := hg.smooth
    change ContDiff ℝ ∞ (fun w : ℝ × ℝ => reCLM (g w.1 * Complex.exp (n*I*ofRealCLM w.2)))
    fun_prop
  | add _ _ ih ik => exact ih.add ik

theorem radial (h : Cell f) (θ : ℝ) : ContDiff ℝ ∞ (fun z => f z θ) :=
  h.smooth.comp (contDiff_id.prodMk (contDiff_const (c := θ)))

theorem scale (h : Cell f) (r : ℝ) : Cell (fun z θ => r*f z θ) := by
  induction h with
  | basic n hg =>
    simp only [mode,wave_scale]
    exact basic n (hg.scale r)
  | add _ _ ih ik => simp only [mul_add]; exact ih.add ik

theorem sub (h : Cell f) (k : Cell g) : Cell (fun z θ => f z θ - g z θ) := by
  simpa only [neg_one_mul,sub_eq_add_neg] using h.add (k.scale (-1))

theorem mul (h : Cell f) (k : Cell g) : Cell (fun z θ => f z θ * g z θ) := by
  induction h with
  | basic n hf =>
    induction k with
    | basic m hg =>
      simp only [mode,wave_mul]
      exact ((basic (n+m) (hf.mul hg)).add (basic (n-m) (hf.mul hg.bar))).scale _
    | add _ _ ih ik => simp only [mul_add]; exact ih.add ik
  | add _ _ ih ik => simp only [add_mul]; exact ih.add ik

theorem times_z (h : Cell f) : Cell (fun z θ => z*f z θ) := by
  induction h with
  | basic n hg =>
    simp only [mode,wave_scale]
    exact basic n hg.times_z
  | add _ _ ih ik => simp only [mul_add]; exact ih.add ik

theorem times_trig (h : Cell f) (k : Trig a) : Cell (fun z θ => f z θ * a θ) := by
  induction h with
  | @basic n g hg =>
    induction k with
    | basic m u =>
      have he (z θ) : mode n g z θ * wave m u θ = (1/2:ℝ) *
          (wave (n+m) (u*g z) θ + wave (n-m) (conj u*g z) θ) := by
        rw [mode,wave_mul,mul_comm (g z),mul_comm (g z)]
      simp_rw [he]
      exact ((basic (n+m) (hg.scale u)).add (basic (n-m) (hg.scale (conj u)))).scale _
    | add _ _ ih ik => simp only [mul_add]; exact ih.add ik
  | add _ _ ih ik => simp only [add_mul]; exact ih.add ik

end Cell
end NavierStokes.Layers
