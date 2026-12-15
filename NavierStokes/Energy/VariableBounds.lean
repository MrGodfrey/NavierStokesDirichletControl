module

public import NavierStokes.Energy.PhysicalCompactness

/-!
# Uniform Galerkin estimates for stage-dependent forcing

Only the common L² bound of the forces enters the time modulus. In
particular, the force may depend on the solution at the same stage.
-/

@[expose] public section

open Set MeasureTheory

noncomputable section

namespace NavierStokes.Energy.Galerkin

theorem interval_sq_le_of_lpNorm_le {E : Type*} [NormedAddCommGroup E]
    {a b C : ℝ} {g : ℝ → E} (hab : a ≤ b) (hg : MemLp g 2 (volume.restrict (Icc a b)))
    (hC : lpNorm g 2 (volume.restrict (Icc a b)) ≤ C) :
    (∫ t in a..b, ‖g t‖ ^ 2) ≤ C ^ 2 := by
  rw [← lpNorm_two_sq hab hg]
  exact pow_le_pow_left₀ lpNorm_nonneg hC 2

end NavierStokes.Energy.Galerkin

namespace NavierStokes.Domain

open Energy.Galerkin

variable {d : ℕ} (D : Domain d) {a b ν C : ℝ} {y : D.Velocity} {hd : d = 2 ∨ d = 3}
  {g : ℝ → D.VDual} {n : ℕ} {u : ℝ → D.trial n}

/-- The common mass budget for forces with L² norm at most C. -/
def variableBudget (ν C : ℝ) (y : D.Velocity) : ℝ :=
  ‖y‖ ^ 2 + C ^ 2 / (ν / D.graphFactor)

set_option maxHeartbeats 600000 in
theorem variable_force_sq (hab : a ≤ b) (hg : MemLp g 2 (volume.restrict (Icc a b)))
    (hC : lpNorm g 2 (volume.restrict (Icc a b)) ≤ C) :
    (∫ t in a..b, ‖g t‖ ^ 2) ≤ C ^ 2 :=
  interval_sq_le_of_lpNorm_le (E := D.VDual) (g := g) hab hg hC

theorem variable_budget_le (hab : a ≤ b) (hν : 0 < ν)
    (hg : MemLp g 2 (volume.restrict (Icc a b)))
    (hC : lpNorm g 2 (volume.restrict (Icc a b)) ≤ C) :
    D.freeBudget ν a b g y ≤ D.variableBudget ν C y := by
  exact add_le_add_right (div_le_div_of_nonneg_right
    (D.variable_force_sq hab hg hC) (div_pos hν D.graphFactor_pos).le) _

theorem variable_velocity_bound (hab : a ≤ b) (hν : 0 < ν)
    (hg : MemLp g 2 (volume.restrict (Icc a b)))
    (hC : lpNorm g 2 (volume.restrict (Icc a b)) ≤ C)
    (h : D.SolvesFree hd ν g a b y n u) (t : ℝ) (ht : t ∈ Icc a b) :
    ‖D.VEmbed (D.trialLift n (u t))‖ ≤ Real.sqrt (D.variableBudget ν C y) :=
  (D.free_velocity_bound h hν hg t ht).trans
    (Real.sqrt_le_sqrt (D.variable_budget_le hab hν hg hC))

theorem variable_graph_bound (hab : a ≤ b) (hν : 0 < ν)
    (hg : MemLp g 2 (volume.restrict (Icc a b)))
    (hC : lpNorm g 2 (volume.restrict (Icc a b)) ≤ C)
    (h : D.SolvesFree hd ν g a b y n u) :
    lpNorm (fun t => D.trialLift n (u t)) 2 (volume.restrict (Icc a b)) ≤
      Real.sqrt (D.variableBudget ν C y / (ν / D.graphFactor)) :=
  Real.le_sqrt_of_sq_le ((D.free_graph_bound h hab hν hg).trans
    (div_le_div_of_nonneg_right (D.variable_budget_le hab hν hg hC)
      (div_pos hν D.graphFactor_pos).le))

theorem variable_pairing_energy_bound (hab : a ≤ b) (hν : 0 < ν)
    (hg : MemLp g 2 (volume.restrict (Icc a b)))
    (hC : lpNorm g 2 (volume.restrict (Icc a b)) ≤ C)
    (h : D.SolvesFree hd ν g a b y n u) :
    (∫ t in a..b, ‖D.trialLift n (u t)‖ ^ 2 + ‖g t‖ ^ 2) ≤
      D.variableBudget ν C y / (ν / D.graphFactor) + C ^ 2 :=
  (D.pairing_energy_bound hab hν hg h).trans
    (add_le_add (div_le_div_of_nonneg_right (D.variable_budget_le hab hν hg hC)
      (div_pos hν D.graphFactor_pos).le) (D.variable_force_sq hab hg hC))

set_option maxHeartbeats 600000 in
/-- Uniform equicontinuity requires no convergence of the force sequence. -/
theorem variable_pairing_equicontinuous (hab : a ≤ b) (hν : 0 < ν)
    {f : ℕ → ℝ → D.VDual} (hf : ∀ n, MemLp (f n) 2 (volume.restrict (Icc a b)))
    (hF : ∀ n, lpNorm (f n) 2 (volume.restrict (Icc a b)) ≤ C) {w : ∀ n, ℝ → D.trial n}
    (h : ∀ n, D.SolvesFree hd ν (f n) a b y n (w n)) :
    PairingEquicontinuous (V := D.VGraph) (H := D.Velocity) D.VEmbed
      (fun n t => D.VEmbed (D.trialLift n (w n t))) a b := by
  let M := D.variableBudget ν C y / (ν / D.graphFactor) + C ^ 2
  intro ε hε
  obtain ⟨η, hη, hm⟩ := small_modulus (C := M) hε
  obtain ⟨K, hK, hk⟩ := D.test_rhs_absorb hd (ν := ν)
    (Real.sqrt_nonneg (D.variableBudget ν C y)) hη
  obtain ⟨δ, hδ, hd'⟩ := hm K hK
  refine ⟨δ, hδ, fun n s t hs ht hst z hz => ?_⟩
  let Z := D.trialDatum n (D.VEmbed z)
  rw [D.trial_pair, D.trial_pair]
  refine lt_of_le_of_lt (D.pairing_change hab hη (hf n) (h n) Z
    (D.variable_pairing_energy_bound hab hν (hf n) (hF n) (h n)) ?_ hs ht) (hd' _ hst)
  intro τ hmem
  exact hk _ _ _ (D.variable_velocity_bound hab hν (hf n) (hF n) (h n) τ hmem)
    ((D.spectral.norm n z).trans hz)

end NavierStokes.Domain
