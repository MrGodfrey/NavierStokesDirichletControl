module

public import NavierStokes.Control.Lift
import Mathlib.Tactic.Linarith

/-!
# The normal-trace switch from energy solutions on one interval

The explicit remaining PDE input supplies a whole solution, before a
stopping time, a tolerance, or an L² approximation to the stationary
residual is chosen. There is no smallness assumption on the full incoming
velocity. The damping and energy upper bounds suffice to choose a single
terminal time meeting both the trace and norm requirements.
-/

@[expose] public section

open Set MeasureTheory

namespace NavierStokes.Domain

variable {d : ℕ} (D : Domain d)

/-- Analytic existence obligation on an affine ramp followed by a hold.
The fixed force F y is to be obtained by testing Δy − (y·∇)y in V'.
The energy coefficient 3/2 leaves a half unit for estimating drift and
ramp terms, and a further half unit is used in RawEnergy.prefix. -/
def RampSolutions (Γ : Set (Point d)) (F : D.Velocity → D.VDual) : Prop :=
  ∀ y ∈ D.VNormal Γ, ∃ C₀ C J : ℝ, 0 ≤ C₀ ∧ 2 ≤ C ∧
    ∀ v ∈ D.V, ∃ K : ℝ, ∀ h s : ℝ, 0 < h → 0 < s → s ≤ 1 →
      ∃ (c : ℝ → D.Wall ℝ) (u : D.Path) (z : ℝ → D.VGraph),
        D.NormalControlled Γ v c u 0 (h+s) ∧
        MemLp z 2 (timeMeasure 0 (h+s)) ∧
        (∀ᵐ r ∂timeMeasure 0 (h+s), D.VEmbed (z r) = (u - liftPath v y h) r) ∧
        Growth (u - liftPath v y h) (h+s) ∧
        RawEnergy (F y) h s (C₀ * (h * (1 + K^4) + s * (1 + J^4)))
          (C * (h * (K + K^2)^2)) ‖D.projectV (v-y)‖ z
          (fun t => ‖(u - liftPath v y h) t‖ ^ 2)

variable {D} {Γ : Set (Point d)} {F : D.Velocity → D.VDual}

theorem RampSolutions.interval (solve : D.RampSolutions Γ F) :
    Control.SingleIntervalSolutions (D.NormalReach Γ) D.V (D.VNormal Γ) D.projectV
      (fun u y => u - y ∈ D.V) (fun u y => D.VNorm (u-y))
      (fun y f => ‖F y - D.load f‖) norm := by
  intro y hy
  obtain ⟨C₀,C,J,h₀,hC,hsol⟩ := solve y hy
  refine ⟨C₀,C,J,1,h₀,by linarith,zero_lt_one,?_⟩
  intro ξ _ f hf v hv
  obtain ⟨K,hK⟩ := hsol v hv
  refine ⟨K,fun h s hh hs hs1 => ?_⟩
  obtain ⟨c,u,z,hu,hz,ha,hg,he⟩ := hK h s hh hs hs1
  let P := fun r => ContinuousWithinAt u (Icc 0 (h+s)) r ∧
    D.VEmbed (z r) = (u - liftPath v y h) r
  have hp : ∀ᵐ r ∂timeMeasure 0 (h+s), P r :=
    (hg.strong_ae hu.weak (continuous_liftPath _ _ _)).and ha
  refine ⟨fun r => ‖(u - liftPath v y h) r‖ ^ 2,
    fun r => ∫ q in Ioc 0 r, ‖z q‖^2, fun r => ‖z (h+r)‖^2,
    {r | P (h+r)}, u, ?_, ?_, ?_⟩
  · rw [D.dist_projectV hv]
    exact he.prefix hh.le hs.le hC hz hf
  · exact Control.goodTimeLowerBound_integral hh.le hs hz.norm.integrable_sq
      (fun _ => sq_nonneg _) hp
  · rintro t ⟨ht,hc,htz⟩
    obtain ⟨hr,hty,hE⟩ := hu.hold_stop hh ht ((half_pos hs).trans ht.1) hc htz
    exact ⟨hr,hty,by simp only [hE, one_pow, one_mul, le_rfl]⟩

/-- A single projected tolerance works for every incoming V state.
The time is chosen after that state and may be arbitrarily short. -/
theorem RampSolutions.switch (solve : D.RampSolutions Γ F) :
    Control.TraceSwitch (D.NormalReach Γ) D.V (D.VNormal Γ) D.projectV
      (fun u y η => u - y ∈ D.V ∧ D.SmallH1 (u-y) η) := by
  have approx : Control.SmoothResidualApprox (D.VNormal Γ)
      (fun y f => ‖F y - D.load f‖) := by
    intro y _ ξ hξ
    obtain ⟨f,hf⟩ := D.load_approx (F y) hξ
    exact ⟨f,hf.le⟩
  have sw := Control.traceSwitch_of_single_interval
    (fun u y _ => by rw [dist_eq_norm]; exact D.norm_le_VNorm _) approx solve.interval
  intro y hy η L hη hL
  obtain ⟨ρ,hρ,h⟩ := sw y hy η L hη hL
  refine ⟨ρ,hρ,fun v hv hd => ?_⟩
  obtain ⟨t,ht,htL,u,hr,hu,hdiff,he⟩ := h v hv hd
  exact ⟨t,ht,htL,u,hr,hu,hdiff,(D.smallH1_iff_VNorm hdiff).mpr he⟩

end NavierStokes.Domain
