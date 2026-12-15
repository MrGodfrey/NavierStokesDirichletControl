module

public import NavierStokes.Equations.Targets
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Rest trajectories and zero control

These lemmas verify the weak formulations with actual L² classes, zero
distributional pressure, and genuine surface traces. The stationary
solution is used for waiting and as a reference for null control.
-/

@[expose] public section

open Set MeasureTheory
open scoped ContDiff RealInnerProductSpace

namespace NavierStokes

variable {d : ℕ} {a b : ℝ}

@[simp] theorem scalarForce_zero (e : Point d) : scalarForce e 0 = 0 := by
  funext x
  simp [scalarForce]

theorem interiorControl_zero (ω₀ : Set (Point d)) (a b : ℝ) :
    InteriorControl ω₀ a b 0 :=
  ⟨contDiff_zero_fun, .zero, by simp⟩

namespace Domain

variable (D : Domain d)

theorem smoothBoundaryControl_zero (Γ : Set (Point d)) (a b : ℝ) :
    D.SmoothBoundaryControl Γ a b 0 := by
  refine ⟨0, contDiff_zero_fun, .zero, ?_, fun _ => Lp.coeFn_zero _ _ _⟩
  simp [wallSupport]

theorem tested_zero (i : Fin d) (φ : D.Test a b) (t : ℝ) :
    tested 0 0 i φ t =ᵐ[D.bulk] 0 := by
  filter_upwards [Lp.coeFn_zero (Point d) 2 D.bulk] with x hx
  change (0 : D.Velocity) x = 0 at hx
  simp only [tested, Pi.zero_apply]
  rw [hx]
  simp

theorem momentum_zero (a b : ℝ) : Momentum 0 0 (0 : D.Pressure a b) := by
  intro i φ
  have hi (t : ℝ) := D.tested_zero i φ t
  refine ⟨ae_of_all _ (fun t => (integrable_congr (hi t)).mpr (integrable_zero _ _ _)), ?_, ?_⟩
  · simp_rw [show ∀ t, (∫ x, tested 0 0 i φ t x ∂D.bulk) = 0 from
      fun t => integral_eq_zero_of_ae (hi t)]
    simp
  · simp_rw [show ∀ t, (∫ x, tested 0 0 i φ t x ∂D.bulk) = 0 from
      fun t => integral_eq_zero_of_ae (hi t)]
    simp

@[simp] theorem power_zero (u : D.Path) : D.power u 0 = 0 := by
  funext t
  simp [power]

theorem timeH1_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (a b : ℝ) : D.TimeH1 (0 : ℝ → D.Bulk E) 0 a b :=
  ⟨MemLp.zero, MemLp.zero, ae_of_all _ fun _ => D.hasGrad_zero⟩

theorem weakOn_zero (a b : ℝ) : D.WeakOn 0 a b :=
  fun y => by simp only [Pi.zero_apply, inner_zero_left]; exact continuousOn_const

theorem energyFrom_zero (s b : ℝ) : D.EnergyFrom 0 0 0 s b := by
  intro t _
  simp

theorem lerayHopf_zero (a b : ℝ) : D.LerayHopf 0 0 0 a b where
  initial := rfl
  strong_initial := continuousWithinAt_const
  weak := D.weakOn_zero a b
  values := fun _ _ => D.zero_mem_V.1
  bounded := MemLp.zero
  dirichlet := ae_of_all _ fun _ => D.zero_mem_V
  momentum := ⟨0, D.momentum_zero a b⟩
  spatial_work := ae_of_all _ fun _ => by simp
  work := by rw [power_zero]; exact integrable_zero _ _ _
  energy := ⟨0, D.timeH1_zero a b, D.energyFrom_zero a b,
    ae_of_all _ fun s => D.energyFrom_zero s b⟩

theorem free_zero (a b : ℝ) : D.Free 0 a b := D.lerayHopf_zero a b

theorem timeTraceHalf_zero (a b : ℝ) : D.TimeTraceHalf 0 a b :=
  ⟨MemLp.zero, 0, 0, D.timeH1_zero a b, ae_of_all _ fun _ => D.h10_zero.zero_trace⟩

theorem offPatchZero_zero {E : Type*} [NormedAddCommGroup E] (Γ : Set (Point d)) :
    D.OffPatchZero Γ (0 : D.Wall E) := by
  filter_upwards [Lp.coeFn_zero E 2 D.surface] with x hx
  exact fun _ => hx

theorem normalControlled_zero (Γ : Set (Point d)) (a b : ℝ) :
    D.NormalControlled Γ 0 0 0 a b where
  initial := rfl
  strong_initial := continuousWithinAt_const
  weak := D.weakOn_zero a b
  values := fun _ _ => D.zero_mem_L2Gamma Γ
  spatial := ⟨0, D.timeH1_zero a b⟩
  admissible := ae_of_all _ fun _ => D.VNormal_subset_VGamma Γ (D.V_subset_VNormal Γ D.zero_mem_V)
  momentum := ⟨0, D.momentum_zero a b⟩
  regular := D.timeTraceHalf_zero a b
  off_patch := ae_of_all _ fun _ => D.offPatchZero_zero Γ
  flux := by
    have h := Lp.coeFn_zero ℝ 2 D.surface
    exact ae_of_all _ fun _ =>
      ⟨(integrable_congr h).mpr (integrable_zero _ _ _), integral_eq_zero_of_ae h⟩
  normal := by
    refine ae_of_all _ fun _ => ⟨0, D.h10_zero.zero_trace, ?_⟩
    filter_upwards [Lp.coeFn_zero (Point d) 2 D.surface, Lp.coeFn_zero ℝ 2 D.surface]
      with x hx hy
    change (0 : D.Wall (Point d)) x = (0 : D.Wall ℝ) x • D.normal x
    rw [hx, hy]
    simp

theorem interiorApproximation_zero (ω₀ : Set (Point d)) (e : Point d)
    (T : ℝ) {η : ℝ} (hη : 0 < η) : D.InteriorApproximation ω₀ e 0 0 T η := by
  refine ⟨0, 0, interiorControl_zero _ _ _, ?_, ?_, ?_⟩
  · rw [scalarForce_zero]
    exact D.lerayHopf_zero _ _
  · simpa using hη
  · intro _
    simpa using (smallH1_zero (D := D) (E := Point d) hη)

theorem boundaryApproximation_zero (Γ : Set (Point d))
    (T : ℝ) {η : ℝ} (hη : 0 < η) : D.BoundaryApproximation Γ 0 0 T η := by
  refine ⟨0, 0, D.normalControlled_zero _ _ _, continuousWithinAt_const, ?_, ?_⟩
  · simpa using hη
  · intro _
    simpa using And.intro D.zero_mem_V (smallH1_zero (D := D) (E := Point d) hη)

variable {D} {u : D.Path}

/-- For zero forcing, a Leray–Hopf solution starting at rest stays
at rest at every time. This uses no general uniqueness theorem. -/
theorem LerayHopf.eq_zero_of_initial_zero (h : D.LerayHopf 0 0 u a b)
    {t : ℝ} (ht : t ∈ Icc a b) : u t = 0 := by
  obtain ⟨g, _, energy, _⟩ := h.energy
  have he := energy t ht
  rw [h.initial, power_zero] at he
  have hi : 0 ≤ ∫ r in Ioc a t, ‖g r‖^2 := integral_nonneg fun _ => sq_nonneg _
  simp only [norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), Pi.zero_apply, integral_zero] at he
  apply norm_eq_zero.mp
  nlinarith [norm_nonneg (u t)]

/-- Compatibility check for the exact interior tracking conclusion
when the prescribed trajectory already starts from the input state. -/
theorem Free.track_from_initial {T τ : ℝ} (h : D.Free u 0 T)
    (ω₀ : Set (Point d)) (e : Point d) :
    ∃ (ζ : SpaceTime d → ℝ) (w : D.Path), InteriorControl ω₀ 0 τ ζ ∧
      D.LerayHopf (u 0) (scalarForce e ζ) w 0 T ∧ ∀ t ∈ Icc τ T, w t = u t := by
  refine ⟨0, u, interiorControl_zero _ _ _, ?_, fun _ _ => rfl⟩
  rw [scalarForce_zero]
  exact h

end Domain
end NavierStokes
