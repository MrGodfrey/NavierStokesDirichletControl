module

public import NavierStokes.Energy.NormalLimit
public import NavierStokes.Energy.NormalPassage
public import NavierStokes.Energy.NormalTestBound
public import NavierStokes.Energy.MixedEstimate

/-!
# A convergent sequence of physical mixed-boundary solutions

The datum need only belong to the mass closure of the admissible
normal traces. No smoothness of the patch enters the estimate.
-/

@[expose] public section

open Set Filter MeasureTheory Topology
open scoped RealInnerProductSpace

namespace NavierStokes.Domain

open Energy.Galerkin

variable {d : ℕ} [NeZero d] (D : Domain d) (Γ : Set (Point d)) {a b : ℝ}
  {hd : d = 2 ∨ d = 3} {y : D.Velocity} {w : ∀ n, ℝ → D.mixedTrial Γ n}

set_option maxHeartbeats 950000 in
omit [NeZero d] in
theorem normal_rhs_bound (hd : d = 2 ∨ d = 3) {M ε : ℝ} (hM : 0 ≤ M) (hε : 0 < ε) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x z : D.NormalGraph Γ, ‖D.normalEmbed Γ x‖ ≤ M → ‖z‖ ≤ 1 →
      |-1 * ⟪z.val.val.snd, x.val.val.snd⟫ - D.mixedSkew Γ hd x x z| ≤ K + ε * ‖x‖ ^ 2 := by
  exact (D.normal_test_bound Γ hd hM hε).imp fun _ h =>
    ⟨h.1, fun x z hx hz => h.2 x z hx hz (D.mixedSkew Γ hd x x z) (D.mixedSkew_le Γ hd x z)⟩

set_option maxHeartbeats 600000 in
theorem normal_derivative_bound (hw : ∀ n, D.SolvesMixed Γ hd a b y n (w n)) :
    ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 ≤ K ∧ ∀ n, ∀ᵐ t, t ∈ Icc a b →
      ∀ z : D.mixedTrial Γ n, ‖D.mixedLift Γ n z‖ ≤ 1 →
        |deriv (fun s => ⟪z, w n s⟫) t| ≤ K + ε * ‖D.mixedLift Γ n (w n t)‖ ^ 2 := by
  intro ε hε
  obtain ⟨K, hK, hk⟩ := D.normal_rhs_bound Γ hd (norm_nonneg y) hε
  refine ⟨K, hK, fun n => ?_⟩
  filter_upwards [(hw n).test] with t ht hmem z hz
  have hm : ‖D.normalEmbed Γ (D.mixedLift Γ n (w n t))‖ ≤ ‖y‖ := by
    rw [D.mixedLift_image]
    exact D.mixed_mass_bound Γ (hw n) hmem
  exact (congrArg (fun x : ℝ => |x|) (ht hmem z).deriv).trans_le
    (hk (D.mixedLift Γ n (w n t)) (D.mixedLift Γ n z) hm hz)

set_option maxHeartbeats 600000 in
theorem normal_pairing_equicontinuous (hab : a ≤ b)
    (hw : ∀ n, D.SolvesMixed Γ hd a b y n (w n)) :
    PairingEquicontinuous (V := D.NormalGraph Γ) (H := D.Velocity) (D.normalEmbed Γ)
      (fun n t => D.normalEmbed Γ (D.mixedLift Γ n (w n t))) a b := by
  exact @Frame.time_modulus (D.NormalGraph Γ) D.Velocity _ (D.normalGraphInnerProduct Γ)
    _ _ (D.normalEmbed Γ) (D.mixedSpectral Γ) a b _ hab w (fun n => (hw n).ac)
    (fun n => D.mixed_lift_L2 Γ (hw n)) (fun n => D.mixed_graph_bound Γ (hw n) hab)
    (D.normal_derivative_bound Γ hw)

set_option maxHeartbeats 600000 in
/-- Strong-in-time-integral convergence, graph weak convergence and
uniform scalar tests for the actual skew Galerkin solutions. -/
theorem normal_subsequence (hd : d = 2 ∨ d = 3) (hab : a ≤ b)
    (hy : y ∈ closure (D.VNormal Γ)) :
    ∃ (w : ∀ n, ℝ → D.mixedTrial Γ n) (φ : ℕ → ℕ) (u : D.Path) (v : ℝ → D.NormalGraph Γ),
      D.NormalLimit Γ hd a b y w φ u v := by
  obtain ⟨w, hw⟩ := D.mixed_approximation Γ hd hab y
  have hi : Tendsto (fun n => D.normalEmbed Γ (D.mixedLift Γ n (w n a))) atTop (𝓝 y) := by
    have he (n : ℕ) : D.normalEmbed Γ (D.mixedLift Γ n (w n a)) =
        (D.mixedDatum Γ n y : D.Velocity) := by
      rw [(hw n).initial, D.mixedLift_image]
    simp only [he]
    exact D.mixedDatum_tendsto Γ hy
  have hm (n : ℕ) (t : ℝ) (ht : t ∈ Icc a b) :
      ‖D.normalEmbed Γ (D.mixedLift Γ n (w n t))‖ ≤ ‖y‖ := by
    rw [D.mixedLift_image]
    exact D.mixed_mass_bound Γ (hw n) ht
  have hequi := D.normal_pairing_equicontinuous Γ hab hw
  have hbound := fun n => D.mixed_graph_bound Γ (hw n) hab
  obtain ⟨φ, u, v, hφ, h₀, hc, hmem, hs, hp, hg, he⟩ :=
    D.normal_aubin_lions Γ (f := fun n t => D.mixedLift Γ n (w n t)) hab hequi
      (fun n => D.mixed_lift_L2 Γ (hw n)) hbound hm
      (fun n => D.mixed_lift_continuous Γ (hw n)) hi
  exact ⟨w, φ, u, v, hw, hbound, hi, hφ, h₀, hc, hmem, hs, hp, hg, he⟩

end NavierStokes.Domain
