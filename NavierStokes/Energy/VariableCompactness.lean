module

public import NavierStokes.Energy.VariableBounds

/-!
# Joint compactness for Galerkin equations with varying forces

All tests and estimates refer to the actual force at each stage.
-/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace

namespace NavierStokes.Domain

open Energy Energy.Galerkin

variable {d : ℕ} (D : Domain d) {a b ν C : ℝ} {f : ℕ → ℝ → D.VDual} {y : D.Velocity}

/-- A common subsequence with uniform full-sequence estimates. -/
structure VariableLimit (hd : d = 2 ∨ d = 3) (ν C : ℝ) (f : ℕ → ℝ → D.VDual) (a b : ℝ)
    (y : D.Velocity) (w : ∀ n, ℝ → D.trial n) (φ : ℕ → ℕ)
    (u : ℝ → D.Velocity) (v : ℝ → D.VGraph) : Prop where
  approx : ∀ n, D.SolvesFree hd ν (f n) a b y n (w n)
  force_mem : ∀ n, MemLp (f n) 2 (timeMeasure a b)
  force_bound : ∀ n, lpNorm (f n) 2 (timeMeasure a b) ≤ C
  velocity_bound : ∀ n t, t ∈ Icc a b →
    ‖D.VEmbed (D.trialLift n (w n t))‖ ≤ Real.sqrt (D.variableBudget ν C y)
  uniform : ∀ n, lpNorm (fun t => D.trialLift n (w n t)) 2 (timeMeasure a b) ≤
    Real.sqrt (D.variableBudget ν C y / (ν / D.graphFactor))
  start : Tendsto (fun n => D.VEmbed (D.trialLift n (w n a))) atTop (𝓝 y)
  strict : StrictMono φ
  initial : u a = y
  weakOn : D.WeakOn u a b
  mass : MemLp u 2 (timeMeasure a b)
  strong : Tendsto (fun n => lpNorm
    (fun t => D.VEmbed (D.trialLift (φ n) (w (φ n) t)) - u t) 2 (timeMeasure a b)) atTop (𝓝 0)
  point : ∀ z : D.Velocity, TendstoUniformlyOn
    (fun n t => ⟪z, D.VEmbed (D.trialLift (φ n) (w (φ n) t))⟫)
    (fun t => ⟪z, u t⟫) atTop (Icc a b)
  graph : WeakL2 (timeMeasure a b) atTop (fun n t => D.trialLift (φ n) (w (φ n) t)) v
  identify : (fun t => D.VEmbed (v t)) =ᵐ[timeMeasure a b] u

set_option maxHeartbeats 600000 in
/-- Extract from a prescribed sequence of solutions. Neither convergence nor
a prescribed dependence of the forces on the velocities is required. -/
theorem variable_subsequence (hd : d = 2 ∨ d = 3) (hab : a ≤ b) (hν : 0 < ν)
    (hf : ∀ n, MemLp (f n) 2 (timeMeasure a b))
    (hF : ∀ n, lpNorm (f n) 2 (timeMeasure a b) ≤ C) (hy : y ∈ closure D.V)
    {w : ∀ n, ℝ → D.trial n} (hw : ∀ n, D.SolvesFree hd ν (f n) a b y n (w n)) :
    ∃ (φ : ℕ → ℕ) (u : ℝ → D.Velocity) (v : ℝ → D.VGraph),
      D.VariableLimit hd ν C f a b y w φ u v := by
  have hμ : timeMeasure a b = volume.restrict (Icc a b) :=
    Measure.restrict_congr_set Ioo_ae_eq_Icc
  have hf' := hf
  have hF' := hF
  rw [hμ] at hf' hF'
  have histart : Tendsto (fun n => D.VEmbed (D.trialLift n (w n a))) atTop (𝓝 y) := by
    have he (n : ℕ) : D.VEmbed (D.trialLift n (w n a)) = (D.trialDatum n y : D.Velocity) := by
      rw [(hw n).initial, D.trialLift_image]
    simp only [he]
    exact D.trialDatum_tendsto hy
  have hmem : ∀ n, MemLp (fun t => D.trialLift n (w n t)) 2 (timeMeasure a b) := by
    rw [hμ]
    exact fun n => D.free_lift_L2 (hw n)
  have hbound : ∀ n, lpNorm (fun t => D.trialLift n (w n t)) 2 (timeMeasure a b) ≤
      Real.sqrt (D.variableBudget ν C y / (ν / D.graphFactor)) := by
    rw [hμ]
    exact fun n => D.variable_graph_bound hab hν (hf' n) (hF' n) (hw n)
  have hmass := fun n => D.variable_velocity_bound hab hν (hf' n) (hF' n) (hw n)
  have hequi := D.variable_pairing_equicontinuous hab hν hf' hF' hw
  obtain ⟨φ, u, v, hφ, hu, hc, hm, hs, hp, hg, hident⟩ :=
    aubin_lions (V := D.VGraph) (H := D.Velocity) (i := D.massInclusion)
      (v := fun n t => D.trialLift n (w n t)) D.VEmbed_compact hequi hmem hbound
      (Real.sqrt_nonneg (D.variableBudget ν C y)) hmass
      (fun n => D.free_lift_continuous (hw n)) hab histart
  exact ⟨φ, u, v, hw, hf, hF, hmass, hbound, histart, hφ, hu, hc, hm, hs, hp, hg, hident⟩

end NavierStokes.Domain
