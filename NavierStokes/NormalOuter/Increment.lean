module

public import NavierStokes.NormalOuter.Pressure
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-! # The two successive increments of the Navier–Stokes operator -/

@[expose] public section
noncomputable section

open Set Filter
open scoped ContDiff Topology RealInnerProductSpace

namespace NavierStokes.NormalOuter

open Domain NormalWave Linear

variable {d : ℕ} {D : Domain d} {J : Set ℝ} {k : ℕ} {B M δ : ℝ}
  {U V : SpaceTime d → Point d} {A L W H : ℝ → SpaceTime d → Point d}
  {πA πL πW q : ℝ → SpaceTime d → ℝ}

variable {x : Point d}

theorem adv_square (r : ℝ) (V : SpaceTime d → Point d) :
    adv (r • V) (r • V) = r^2 • adv V V := by
  funext z
  simp only [adv,Pi.smul_apply,fderiv_const_smul_field,smul_apply]
  rw [show ((0:ℝ),r • V z) = r • ((0:ℝ),V z) by simp,map_smul,smul_smul,sq]

theorem adv_run (hs : ContDiff ℝ ∞ H.uncurry) (δ t : ℝ) (x : Point d) :
    adv (run δ H) (run δ H) (t,x) = adv (H (t/δ^2)) (H (t/δ^2)) (t,x) := by
  rw [adv_at (run_smooth hs δ),adv_at (slice_smooth hs _)]
  rfl

namespace Data

variable (h : Data D J k M B U A L W H πA πL πW q)
include h

theorem after_pressure (hδ : 0 < δ) {p : SpaceTime d → ℝ} (hp : ContDiff ℝ ∞ p)
    (t : ℝ) (hx : x ∈ D.carrier) :
    D.pointNS (sectionAt (U + velocity δ A L W H)) (sectionAt (p + pressure δ A L W πA πL πW q)) t x -
      D.pointNS (sectionAt U) (sectionAt p) t x =
    let Z := harmonicPart δ A L W
    let V := (δ*Real.sqrt δ) • run δ H
    mix U Z (t,x) +
      ((δ*Real.sqrt δ) • slow (H (t/δ^2)) (t,x) -
        (Real.sqrt δ)⁻¹ • mix U (A (t/δ^2)) (t,x)) +
      adv V V (t,x) + mix U V (t,x) + mix Z V (t,x) := by
  let Z := harmonicPart δ A L W
  let r := bernoulli Z (harmonicPart δ πA πL πW)
  let V := (δ*Real.sqrt δ) • run δ H
  let P := (-(Real.sqrt δ)⁻¹) • run δ q
  have hZ : ContDiff ℝ ∞ Z := h.Z_smooth δ
  have hV : ContDiff ℝ ∞ V := (run_smooth h.correction.smooth δ).const_smul (δ*Real.sqrt δ)
  have hr : ContDiff ℝ ∞ r := bernoulli_smooth hZ (h.φ_smooth δ)
  have hP : ContDiff ℝ ∞ P := (run_smooth h.correction.pressure δ).const_smul (-(Real.sqrt δ)⁻¹)
  have hUZ : ContDiff ℝ ∞ (U+Z) := h.smooth.add hZ
  have hpr : ContDiff ℝ ∞ (p+r) := hp.add hr
  have h₁ := ns_increment h.smooth hZ hp hr t hx
  have h₂ := ns_increment hUZ hV hpr hP t hx
  have h₃ : slow Z (t,x) + adv Z Z (t,x) + gradField r (t,x) = 0 :=
    bernoulli_cancel hZ (h.φ_smooth δ) (fun r _ => h.Z_grad δ r) (fun r _ => h.Z_div δ r) t hx
  have h₄ : slow V (t,x) + gradField P (t,x) = _ := h.projected_cancel hδ t hx
  have he : mix (U+Z) V = mix U V + mix Z V := by
    rw [mix_comm,mix_add h.smooth hZ,mix_comm V U,mix_comm V Z]
  rw [h₃,zero_add] at h₁
  rw [he,Pi.add_apply] at h₂
  change D.pointNS (sectionAt (U+(Z+V))) (sectionAt (p+(r+P))) t x - _ =
    mix U Z (t,x) + _ + adv V V (t,x) + mix U V (t,x) + mix Z V (t,x)
  rw [← add_assoc U,← add_assoc p,sub_eq_iff_eq_add.mp h₂,sub_eq_iff_eq_add.mp h₁,← h₄]
  abel

theorem harmonic_mix (δ t : ℝ) (x : Point d) (V : SpaceTime d → Point d) :
    mix V (harmonicPart δ A L W) (t,x) =
      (Real.sqrt δ)⁻¹ • mix V (run δ A) (t,x) +
      (δ*Real.sqrt δ) • mix V (run δ L) (t,x) + δ • mix V (run δ W) (t,x) := by
  have ha := run_smooth h.leading.smooth δ
  have hl := run_smooth h.linear.smooth δ
  have hw := run_smooth h.higher.smooth δ
  unfold harmonicPart
  erw [mix_add ((ha.const_smul (Real.sqrt δ)⁻¹).add (hl.const_smul (δ*Real.sqrt δ)))
    (hw.const_smul δ),mix_add (ha.const_smul (Real.sqrt δ)⁻¹) (hl.const_smul (δ*Real.sqrt δ)),
    mix_smul ha,mix_smul hl,mix_smul hw]
  rfl

end Data

end NavierStokes.NormalOuter
