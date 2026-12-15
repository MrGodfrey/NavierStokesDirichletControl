module

public import NavierStokes.Energy.DriftEstimate
public import NavierStokes.Energy.DriftStage
public import NavierStokes.Energy.GraphTestVariable

/-!
# Global solutions with an L⁴ to V' drift

At each finite stage the forcing is evaluated on that stage's velocity.
The uniform estimate for this particular forcing gives a compact sequence.
The strong convergence of the drift then identifies the weak equation and
the work integrals, including the inequalities with later starting times.
-/

@[expose] public section

open Set MeasureTheory

namespace NavierStokes.Domain

variable {d : ℕ} (D : Domain d) (hd : d = 2 ∨ d = 3)
    {a b : ℝ} {B : ℝ → D.Drift} {g : ℝ → D.VDual} {y : D.Velocity}

theorem solveDrift_global (hab : a ≤ b) (hB : ContinuousOn B (Icc a b))
    (hg : MemLp g 2 (volume.restrict (Icc a b))) (hy : y ∈ closure D.V) :
    ∃ (u : D.Path) (z : ℝ → D.VGraph),
      MemLp z 2 (timeMeasure a b) ∧ MemLp (D.driftForce hd B g z) 2 (timeMeasure a b) ∧
      u a = y ∧ ContinuousWithinAt u (Icc a b) a ∧ D.WeakOn u a b ∧
      (∀ᵐ t ∂timeMeasure a b, D.VEmbed (z t) = u t) ∧
      Pressure.GraphWeak hd z (D.driftForce hd B g z) a b ∧
      D.GraphEnergyFrom u z (D.driftForce hd B g z) 1 a b ∧
      ∀ᵐ s ∂timeMeasure a b, D.GraphEnergyFrom u z (D.driftForce hd B g z) 1 s b := by
  choose w hw using fun n => D.solveDrift hd hab 1 hB hg n y
  let f := fun n => D.driftForce hd B g (fun t => D.trialLift n (w n t))
  have hμ : timeMeasure a b = volume.restrict (Icc a b) :=
    Measure.restrict_congr_set Ioo_ae_eq_Icc
  have hf (n : ℕ) : MemLp (f n) 2 (timeMeasure a b) := by
    rw [hμ]
    exact D.driftForce_mem hd hB hg (D.free_lift_L2 (hw n))
  obtain ⟨C,hC⟩ := D.driftForce_bound hd hab zero_lt_one hB hg y
  obtain ⟨φ,u,z,H⟩ := D.variable_subsequence hd hab zero_lt_one hf
    (fun n => hC n (w n) (hw n)) hy hw
  have hz := H.graph.limit
  have hF : MemLp (D.driftForce hd B g z) 2 (timeMeasure a b) := by
    rw [hμ] at hz ⊢
    exact D.driftForce_mem hd hB hg hz
  obtain ⟨U,hU⟩ := H.graphSolution hab hF (H.driftForce_tendsto hB)
  exact ⟨U,z,hz,hF,hU⟩

end NavierStokes.Domain
