module

public import NavierStokes.NormalWave.Calculus
import Mathlib.Tactic.Ring

/-!
# Conjugating the spatial Laplacian by a complex exponential

All derivatives are real derivatives. No holomorphic extension of a
boundary datum or of the domain is needed.
-/

@[expose] public section

open Set Filter
open scoped ContDiff RealInnerProductSpace Topology

noncomputable section

namespace NavierStokes.NormalWave

variable {d : ℕ}

open Complex

variable {x : Point d} {p u v : Scalar d}

def wave (K : ℂ) (p u : Scalar d) (x : Point d) := exp (K*p x) * u x

theorem part_scale (hu : ContDiffAt ℝ ∞ u x) (c : ℂ) (i : Fin d) :
    part i (fun z => c * u z) x = c * part i u x := by
  have h := (hu.differentiableAt (by simp)).hasFDerivAt.const_mul c
  rw [part,h.fderiv]
  rfl

theorem wave_smooth (hp : ContDiffAt ℝ ∞ p x) (hu : ContDiffAt ℝ ∞ u x) (K : ℂ) :
    ContDiffAt ℝ ∞ (wave K p u) x :=
  (contDiffAt_const.mul hp).cexp.mul hu

theorem part_wave (hp : ContDiffAt ℝ ∞ p x) (hu : ContDiffAt ℝ ∞ u x) (K : ℂ) (i : Fin d) :
    part i (wave K p u) x =
      exp (K*p x) * (part i u x + K * part i p x * u x) := by
  have h := ((hp.differentiableAt (by simp)).hasFDerivAt.const_mul K).cexp
  unfold wave
  rw [part_mul (contDiffAt_const.mul hp).cexp hu]
  simp only [part,h.fderiv,smul_apply,smul_eq_mul]
  ring

abbrev Near (x : Point d) (f : Scalar d) := ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ f y

theorem part_congr {f g : Scalar d} (h : f =ᶠ[𝓝 x] g) (i : Fin d) :
    part i f x = part i g x := by rw [part,part,h.fderiv_eq]

theorem second_wave (hp : Near x p) (hu : Near x u) (K : ℂ) (i : Fin d) :
    part i (part i (wave K p u)) x = exp (K*p x) *
      (K^2 * (part i p x * part i p x) * u x +
        K * (2 * (part i p x * part i u x) + part i (part i p) x * u x) +
          part i (part i u) x) := by
  have he : part i (wave K p u) =ᶠ[𝓝 x]
      wave K p (fun z => part i u z + K * part i p z * u z) := by
    filter_upwards [hp,hu] with z hz hz'
    exact part_wave hz hz' K i
  have h₁ := hp.self_of_nhds
  have h₂ := hu.self_of_nhds
  have h₃ := part_smooth h₁ i
  have h₄ := part_smooth h₂ i
  have h₅ : ContDiffAt ℝ ∞ (fun z => K * part i p z) x := contDiffAt_const.mul h₃
  rw [part_congr he,part_wave h₁ (h₄.add (h₅.mul h₂)),part_add h₄ (h₅.mul h₂),
    part_mul h₅ h₂,part_scale h₃]
  ring

theorem lap_wave (hp : Near x p) (hu : Near x u) (K : ℂ) :
    lap (wave K p u) x = exp (K*p x) *
      (K^2 * pair p p x * u x + K * transport p u x + lap u x) := by
  simp only [lap,second_wave hp hu,transport,pair,Finset.mul_sum,Finset.sum_mul,
    ← Finset.sum_add_distrib]

theorem lap_add (hu : Near x u) (hv : Near x v) :
    lap (fun z => u z + v z) x = lap u x + lap v x := by
  rw [lap,lap,lap,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have he : part i (fun z => u z + v z) =ᶠ[𝓝 x] fun z => part i u z + part i v z := by
    filter_upwards [hu,hv] with z hz hz'
    exact part_add hz hz' i
  rw [part_congr he,part_add (part_smooth hu.self_of_nhds i)
    (part_smooth hv.self_of_nhds i)]

theorem lap_scale (hu : Near x u) (c : ℂ) :
    lap (fun z => c * u z) x = c * lap u x := by
  rw [lap,lap,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have he : part i (fun z => c * u z) =ᶠ[𝓝 x] fun z => c * part i u z :=
    hu.mono fun _ hx => part_scale hx c i
  rw [part_congr he,part_scale (part_smooth hu.self_of_nhds i)]

end NavierStokes.NormalWave
