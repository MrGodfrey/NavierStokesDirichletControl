module

public import NavierStokes.Spaces.ZeroExtend
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Uniform estimates for translations in the test function topology

Differentiating a difference quotient in space gives the same difference
quotient for the Fréchet derivative. This reduces convergence of every
seminorm to the mean value estimate for one derivative.
-/

@[expose] public section

open Set Filter Topology Metric
open scoped ContDiff

noncomputable section

namespace NavierStokes.Potential

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F}

def transError (f : E → F) (v : E) (t : ℝ) (x : E) : F :=
  t⁻¹ • (f (x + t • v) - f x) - fderiv ℝ f x v

theorem transError_fderiv (hf : ContDiff ℝ ∞ f) (v : E) (t : ℝ) :
    fderiv ℝ (transError f v t) = transError (fderiv ℝ f) v t := by
  have h := hf.differentiable (by simp)
  have g := (hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp)
  have hu : Differentiable ℝ (fun x => f (x + t • v) - f x) :=
    (h.comp (differentiable_id.add_const _)).sub h
  funext x
  change fderiv ℝ (t⁻¹ • (fun y => f (y + t • v) - f y) - (fun y => fderiv ℝ f y v)) x = _
  rw [fderiv_sub ((hu x).const_smul _) ((g x).clm_apply (differentiableAt_const v)),
    fderiv_const_smul (hu x), fderiv_fun_sub (f := fun y => f (y + t • v)) ((h _).comp x (differentiableAt_id.add_const (t • v))) (h x),
    fderiv_clm_apply (g x) (differentiableAt_const v)]
  have he : (fderiv ℝ (fderiv ℝ f) x).flip v = fderiv ℝ (fderiv ℝ f) x v := by
    ext w
    exact (hf.contDiffAt.isSymmSndFDerivAt (by simp)).eq w v
  simp only [fderiv_const_apply, ContinuousLinearMap.comp_zero, zero_add, he, transError,
    fderiv_comp_add_right]

theorem transError_small (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (v : E) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t : ℝ in 𝓝[≠] 0, ∀ x, ‖transError f v t x‖ ≤ ε := by
  have g : UniformContinuous (fderiv ℝ f) :=
    (hc.fderiv (𝕜 := ℝ)).uniformContinuous_of_continuous (hf.continuous_fderiv (by simp))
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuous_iff.mp g (ε / (‖v‖ + 1)) (by positivity)
  have hs : Tendsto (fun t : ℝ => t • v) (𝓝[≠] 0) (𝓝 (0 : E)) := by
    simpa using ((tendsto_id.mono_left (nhdsWithin_le_nhds (s := ({0} : Set ℝ)ᶜ)
      (a := 0))).smul (tendsto_const_nhds (x := v)))
  filter_upwards [hs (ball_mem_nhds _ hδ), self_mem_nhdsWithin] with t ht ht' x
  have ht0 : t ≠ 0 := ht'
  have hmem : x + t • v ∈ ball x δ := by simpa [mem_ball, dist_eq_norm] using ht
  have hdiff : ∀ z ∈ ball x δ, ‖fderiv ℝ f z - fderiv ℝ f x‖ ≤ ε / (‖v‖ + 1) :=
    fun z hz => by rw [← dist_eq_norm]; exact (h hz).le
  have hb : ‖f (x + t • v) - f x - fderiv ℝ f x (x + t • v - x)‖ ≤
      ε / (‖v‖ + 1) * ‖x + t • v - x‖ := (convex_ball x δ).norm_image_sub_le_of_norm_fderiv_le'
    (fun z _ => hf.differentiable (by simp) z)
    hdiff (mem_ball_self hδ) hmem
  rw [add_sub_cancel_left, map_smul] at hb
  rw [transError, ← inv_smul_smul₀ ht0 (fderiv ℝ f x v), ← smul_sub, norm_smul,
    Real.norm_eq_abs, abs_inv, inv_mul_le_iff₀ (abs_pos.mpr ht0)]
  rw [norm_smul, Real.norm_eq_abs, ← mul_assoc, mul_right_comm] at hb
  refine hb.trans ?_
  rw [mul_comm |t|]
  gcongr
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  linarith

theorem transError_iterated (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (v : E) {ε : ℝ} (hε : 0 < ε) (n : ℕ) :
    ∀ᶠ t : ℝ in 𝓝[≠] 0, ∀ x, ‖iteratedFDeriv ℝ n (transError f v t) x‖ ≤ ε := by
  induction n generalizing F with
  | zero => simpa only [norm_iteratedFDeriv_zero] using transError_small hf hc v hε
  | succ n ih =>
    simp only [← norm_iteratedFDeriv_fderiv, transError_fderiv hf]
    exact ih (F := E →L[ℝ] F) (hf.fderiv_right (m := ∞) (by simp)) (hc.fderiv (𝕜 := ℝ))

end NavierStokes.Potential
