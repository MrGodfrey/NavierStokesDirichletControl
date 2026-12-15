module

public import NavierStokes.NormalOuter.Harmonic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp

/-! # Bernoulli cancellation and the fast projected pressure -/

@[expose] public section
noncomputable section

open Set Filter
open scoped ContDiff Topology RealInnerProductSpace

namespace NavierStokes.NormalOuter

open Domain NormalWave Linear

variable {d : ℕ} {D : Domain d} {J : Set ℝ} {k : ℕ} {B M δ : ℝ}
  {U V : SpaceTime d → Point d} {A L W H : ℝ → SpaceTime d → Point d}
  {πA πL πW q : ℝ → SpaceTime d → ℝ}

variable {t : ℝ} {x : Point d}

def bernoulli (U : SpaceTime d → Point d) (φ : SpaceTime d → ℝ) (z : SpaceTime d) :=
  -(deriv (fun s => φ (s,z.2)) z.1 + kinetic (sectionAt U z.1) z.2)

def pressure (δ : ℝ) (A L W : ℝ → SpaceTime d → Point d)
    (πA πL πW q : ℝ → SpaceTime d → ℝ) :=
  bernoulli (harmonicPart δ A L W) (harmonicPart δ πA πL πW) +
    (-(Real.sqrt δ)⁻¹) • run δ q

theorem bernoulli_smooth {φ : SpaceTime d → ℝ} (hU : ContDiff ℝ ∞ U) (hf : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (bernoulli U φ) :=
  ((Layers.time_smooth (u := sectionAt φ) hf).add
    ((contDiff_const (c := (2:ℝ)⁻¹)).mul (hU.inner ℝ hU))).neg

theorem bernoulli_cancel {φ : SpaceTime d → ℝ}
    (hU : ContDiff ℝ ∞ U) (hf : ContDiff ℝ ∞ φ)
    (hg : ∀ t, ∀ x ∈ D.carrier, gradient (sectionAt φ t) x = U (t,x))
    (hd : ∀ t, ∀ x ∈ D.carrier, Piola.div (sectionAt U t) x = 0)
    (t : ℝ) (hx : x ∈ D.carrier) :
    slow U (t,x) + adv U U (t,x) + gradField (bernoulli U φ) (t,x) = 0 := by
  have hp : D.ScalarFamily (sectionAt φ) := hf.contDiffOn
  have hv := section_smooth hU t
  have hs := section_smooth hf t
  have he : gradient (sectionAt φ t) =ᶠ[𝓝 x] sectionAt U t :=
    (D.isOpen.eventually_mem hx).mono fun y hy => hg t y hy
  have hsym : ContinuousLinearMap.adjoint (fderiv ℝ (sectionAt U t) x) =
      fderiv ℝ (sectionAt U t) x := by
    rw [← he.fderiv_eq]
    exact gradient_adjoint hs.contDiffAt
  have hl := laplace_of_gradient hv hs (fun _ hy => hg t _ hy) (hd t) hx
  have ht : part (1,0) U (t,x) =
      gradient (fun y => deriv (fun s => φ (s,y)) t) x := by
    have h := hp.gradient_time t hx
    have heq : (fun s => gradient (sectionAt φ s) x) = fun s => sectionAt U s x :=
      funext fun s => hg s x hx
    rw [heq] at h
    exact (ReturnMotion.time_partial (G := sectionAt U)
      (hU.differentiable (by simp) (t,x))).unique h
  have h₁ : DifferentiableAt ℝ (fun y => deriv (fun s => φ (s,y)) t) x :=
    closure_diff_at (hp.time_smooth.spatial t) hx
  have hu := hv.differentiable (by simp) x
  have h₂ : DifferentiableAt ℝ (kinetic (sectionAt U t)) x := (hu.inner ℝ hu).const_mul _
  have hb : gradField (bernoulli U φ) (t,x) = -(part (1,0) U (t,x) + adv U U (t,x)) := by
    rw [ht,adv_at hU,← show gradient (kinetic (sectionAt U t)) x =
      fderiv ℝ (sectionAt U t) x (sectionAt U t x) from by rw [kinetic_gradient hu,hsym]]
    change gradient (fun y => -(deriv (fun s => φ (s,y)) t + kinetic (sectionAt U t) y)) x = _
    rw [gradient,fderiv_fun_neg,fderiv_fun_add h₁ h₂,map_neg,map_add]
    rfl
  rw [hb,slow,Pi.sub_apply,← lap_at hU t hx,hl,sub_zero,add_neg_cancel]

namespace Data

variable (h : Data D J k M B U A L W H πA πL πW q)
include h

theorem pressure_smooth (δ : ℝ) : ContDiff ℝ ∞ (pressure δ A L W πA πL πW q) :=
  (bernoulli_smooth (h.Z_smooth δ) (h.φ_smooth δ)).add
    ((run_smooth h.correction.pressure δ).const_smul (-(Real.sqrt δ)⁻¹))

theorem projected_cancel (hδ : 0 < δ) (t : ℝ) (hx : x ∈ D.carrier) :
    slow ((δ*Real.sqrt δ) • run δ H) (t,x) +
      gradField ((-(Real.sqrt δ)⁻¹) • run δ q) (t,x) =
      (δ*Real.sqrt δ) • slow (H (t/δ^2)) (t,x) -
        (Real.sqrt δ)⁻¹ • mix U (A (t/δ^2)) (t,x) := by
  have hs := section_smooth (run_smooth h.correction.pressure δ) t
  have hp : gradField ((-(Real.sqrt δ)⁻¹) • run δ q) (t,x) =
      (-(Real.sqrt δ)⁻¹) • gradient (sectionAt (q (t/δ^2)) t) x :=
    grad_smul hs _ x
  have he : (δ*Real.sqrt δ) * (δ^2)⁻¹ = (Real.sqrt δ)⁻¹ := by
    have hr := Real.sqrt_pos.mpr hδ
    field_simp
    exact Real.sq_sqrt hδ.le
  rw [hp,slow_smul,Pi.smul_apply,slow_run h.correction.smooth δ t hx
    (h.correction.fast _ t _ hx),smul_add,smul_smul,he,smul_sub,neg_smul]
  abel

end Data

end NavierStokes.NormalOuter
