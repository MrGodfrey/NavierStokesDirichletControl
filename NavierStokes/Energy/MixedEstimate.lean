module

public import NavierStokes.Energy.MixedBalance
public import NavierStokes.Energy.PhysicalEstimate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Uniform bounds for the mixed Galerkin trajectories

The L² mass is nonincreasing. To bound the full graph norm one integrates
the mass bound and adds the exact dissipation, without requiring any
Dirichlet portion of the boundary to have positive measure.
-/

@[expose] public section

open Set MeasureTheory

noncomputable section

namespace NavierStokes.Domain

open Energy.Galerkin

variable {d : ℕ} [NeZero d] (D : Domain d) (Γ : Set (Point d)) {a b : ℝ}
    {hd : d = 2 ∨ d = 3} {n : ℕ} {y : D.Velocity} {u : ℝ → D.mixedTrial Γ n}

theorem mixed_lift_L2 (h : D.SolvesMixed Γ hd a b y n u) :
    MemLp (fun t => D.mixedLift Γ n (u t)) 2 (timeMeasure a b) :=
  (continuous_memLp_two (D.mixed_lift_continuous Γ h)).mono_measure
    (Measure.restrict_mono Ioo_subset_Icc_self le_rfl)

theorem mixed_mass_bound (h : D.SolvesMixed Γ hd a b y n u) {t : ℝ} (ht : t ∈ Icc a b) :
    ‖u t‖ ≤ ‖y‖ := by
  have ha := left_mem_Icc.mpr (ht.1.trans ht.2)
  have he := D.mixed_balance Γ h ha ht
  have h₀ : ‖u a‖ ≤ ‖y‖ := by
    rw [h.initial]
    exact (D.mixedSpectral Γ).data_norm n y
  refine le_trans ?_ h₀
  exact le_of_sq_le_sq ((le_add_of_nonneg_right
    (mul_nonneg (by norm_num) (integral_nonneg fun _ => sq_nonneg _))).trans_eq he) (norm_nonneg _)

private theorem graph_bound {X : Type*} [NormedAddCommGroup X]
    {v : ℝ → X} {M G : ℝ → ℝ} {R : ℝ}
    (hab : a ≤ b) (hv : ContinuousOn v (Icc a b))
    (hc : ContinuousOn M (Icc a b)) (hg : ContinuousOn G (Icc a b))
    (hn : ∀ t, ‖v t‖ ^ 2 = M t + G t)
    (hM : ∀ t ∈ Icc a b, M t ≤ R) (hpos : 0 ≤ M b)
    (he : M b + 2 * (∫ s in Ioc a b, G s) = M a) :
    lpNorm v 2 (timeMeasure a b) ≤ Real.sqrt ((b - a + 1 / 2) * R) := by
  have hsub := uIcc_subset_Icc (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab)
  have hi := (hc.mono hsub).intervalIntegrable (μ := volume)
  have hm := intervalIntegral.integral_mono_on hab hi (intervalIntegrable_const (c := R)) hM
  rw [intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_of_le hab] at hm
  have hμ : timeMeasure a b = volume.restrict (Icc a b) :=
    Measure.restrict_congr_set Ioo_ae_eq_Icc
  apply Real.le_sqrt_of_sq_le
  rw [hμ, lpNorm_two_sq hab (continuous_memLp_two hv)]
  simp only [hn]
  rw [intervalIntegral.integral_add hi ((hg.mono hsub).intervalIntegrable),
    intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab]
  linarith only [he, hm, hM a (left_mem_Icc.mpr hab), hpos]

theorem mixed_graph_bound (h : D.SolvesMixed Γ hd a b y n u) (hab : a ≤ b) :
    lpNorm (fun t => D.mixedLift Γ n (u t)) 2 (timeMeasure a b) ≤
      Real.sqrt ((b - a + 1 / 2) * ‖y‖ ^ 2) := by
  refine graph_bound (X := D.NormalGraph Γ) (M := fun t => ‖u t‖ ^ 2)
    (G := fun t => ‖(D.mixedLift Γ n (u t)).val.val.snd‖ ^ 2)
    hab (D.mixed_lift_continuous Γ h) ((D.mixed_continuous Γ h).norm.pow 2)
    (D.mixed_gradient_continuous Γ h) ?_
    (fun t ht => pow_le_pow_left₀ (norm_nonneg _) (D.mixed_mass_bound Γ h ht) 2)
    (sq_nonneg _) (D.mixed_balance Γ h (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab))
  intro t
  exact (D.normalGraph_norm_sq Γ (D.mixedLift Γ n (u t))).trans
    (congrArg (fun x : D.Velocity => ‖x‖ ^ 2 + ‖(D.mixedLift Γ n (u t)).val.val.snd‖ ^ 2)
      (D.mixedLift_image Γ n (u t)))

end NavierStokes.Domain
