module

public import NavierStokes.NormalOuter.Increment
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The physical outer residual, split into odd and higher terms -/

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

namespace Data

variable (h : Data D J k M B U A L W H πA πL πW q)
include h

theorem correction_mix (hδ : 0 < δ) (t : ℝ) (x : Point d) :
    mix (harmonicPart δ A L W) ((δ*Real.sqrt δ) • run δ H) (t,x) =
      δ • mix (A (t/δ^2)) (H (t/δ^2)) (t,x) + δ^3 • mix (L (t/δ^2)) (H (t/δ^2)) (t,x) +
      (δ^2*Real.sqrt δ) • mix (W (t/δ^2)) (H (t/δ^2)) (t,x) := by
  have hs := run_smooth h.correction.smooth δ
  rw [mix_smul hs,Pi.smul_apply,mix_comm,h.harmonic_mix,mix_comm (run δ H) (run δ A),
    mix_comm (run δ H) (run δ L),mix_comm (run δ H) (run δ W),
    mix_runs h.leading.smooth h.correction.smooth,
    mix_runs h.linear.smooth h.correction.smooth,mix_runs h.higher.smooth h.correction.smooth]
  have h₁ : δ*Real.sqrt δ*(Real.sqrt δ)⁻¹ = δ :=
    mul_inv_cancel_right₀ (Real.sqrt_pos.mpr hδ).ne' _
  have h₂ : δ*Real.sqrt δ*(δ*Real.sqrt δ) = δ^3 := by
    rw [← sq,mul_pow,Real.sq_sqrt hδ.le]; ring
  have h₃ : δ*Real.sqrt δ*δ = δ^2*Real.sqrt δ := by ring
  simp only [smul_add,smul_smul,h₁,h₂,h₃]

theorem residual (hδ : 0 < δ) {p : SpaceTime d → ℝ} (hp : ContDiff ℝ ∞ p)
    (t : ℝ) (hx : x ∈ D.carrier) :
    D.pointNS (sectionAt (U + velocity δ A L W H)) (sectionAt (p + pressure δ A L W πA πL πW q)) t x -
      D.pointNS (sectionAt U) (sectionAt p) t x =
    run δ (NormalOuter.linear δ U L H) (t,x) + run δ (NormalOuter.higher δ U A L W H) (t,x) := by
  have hs := h.correction.smooth
  have hsq : (δ*Real.sqrt δ)^2 = δ^3 := by rw [mul_pow,Real.sq_sqrt hδ.le]; ring
  rw [h.after_pressure hδ hp t hx]
  dsimp only
  rw [h.harmonic_mix,h.correction_mix hδ,mix_run h.smooth h.leading.smooth,
    mix_run h.smooth h.linear.smooth,mix_run h.smooth h.higher.smooth,adv_square,
    Pi.smul_apply,adv_run hs,hsq,mix_smul (run_smooth hs δ),Pi.smul_apply,mix_run h.smooth hs]
  simp only [run,NormalOuter.linear,NormalOuter.higher,Pi.smul_apply,Pi.add_apply,smul_add]
  abel

end Data

end NavierStokes.NormalOuter
