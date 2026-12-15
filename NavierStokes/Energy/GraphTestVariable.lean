module

public import NavierStokes.Energy.GraphTestEquation
public import NavierStokes.Energy.VariableLimitEnergy
public import NavierStokes.Energy.VariableCompactness

/-!
# Physical Galerkin limit with variable forces

Only the forces on the selected subsequence need converge.
-/

@[expose] public section

open Set Filter MeasureTheory
open scoped Topology RealInnerProductSpace

noncomputable section

namespace NavierStokes.Domain

open Pressure

variable {d : ℕ} {D : Domain d} {hd : d = 2 ∨ d = 3}
    {a b ν C : ℝ} {F : ℕ → ℝ → D.VDual} {f : ℝ → D.VDual} {y : D.Velocity}
    {w : ∀ n, ℝ → D.trial n} {k : ℕ → ℕ} {u : D.Path} {v : ℝ → D.VGraph}

theorem VariableLimit.graphEnergy (h : D.VariableLimit hd ν C F a b y w k u v)
    (hab : a ≤ b) (hν : 0 ≤ ν) (hf : MemLp f 2 (timeMeasure a b))
    (hforce : Tendsto (fun n => lpNorm (fun t => F (k n) t - f t) 2 (timeMeasure a b))
      atTop (𝓝 0)) :
    D.GraphEnergyFrom u v f ν a b ∧
      ∀ᵐ s ∂timeMeasure a b, D.GraphEnergyFrom u v f ν s b := by
  refine D.variableGraphEnergy_initial_ae hν hf h.graph (fun n => h.uniform (k n))
    (fun n => h.force_mem (k n)) hforce (fun _ ht z => (h.point z).tendsto_at ht)
    (fun n _ hs => D.free_graphEnergyFrom (h.approx (k n)) hs) hab ?_ h.mass h.strong
  rw [h.initial]
  exact h.start.comp h.strict.tendsto_atTop

theorem VariableLimit.graphWeak (h : D.VariableLimit hd 1 C F a b y w k u v)
    (hab : a ≤ b) (hf : MemLp f 2 (timeMeasure a b))
    (hforce : Tendsto (fun n => lpNorm (fun t => F (k n) t - f t) 2 (timeMeasure a b))
      atTop (𝓝 0)) : GraphWeak hd v f a b :=
  D.graphWeak_projected_limit h.strict (F := fun n => F (k n)) (fun n => h.force_mem (k n))
    hf hforce h.graph (fun n => h.uniform (k n)) h.identify h.strong
    (fun n _ hφ hs => D.free_test_projected hab (h.approx (k n)) hφ hs)

theorem VariableLimit.graphSolution (h : D.VariableLimit hd 1 C F a b y w k u v)
    (hab : a ≤ b) (hf : MemLp f 2 (timeMeasure a b))
    (hforce : Tendsto (fun n => lpNorm (fun t => F (k n) t - f t) 2 (timeMeasure a b))
      atTop (𝓝 0)) :
    ∃ U : D.Path, U a = y ∧ ContinuousWithinAt U (Icc a b) a ∧ D.WeakOn U a b ∧
      (∀ᵐ t ∂timeMeasure a b, D.VEmbed (v t) = U t) ∧ GraphWeak hd v f a b ∧
      D.GraphEnergyFrom U v f 1 a b ∧
      ∀ᵐ s ∂timeMeasure a b, D.GraphEnergyFrom U v f 1 s b := by
  have he := h.graphEnergy hab zero_le_one hf hforce
  exact ⟨u, h.initial, he.1.strong_initial zero_le_one hab h.weakOn hf h.graph.limit,
    h.weakOn, h.identify, h.graphWeak hab hf hforce, he⟩

end NavierStokes.Domain
