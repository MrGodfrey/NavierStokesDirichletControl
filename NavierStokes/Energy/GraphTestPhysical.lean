module

public import NavierStokes.Energy.GraphTestEquation
public import NavierStokes.Energy.PhysicalCompactness
public import NavierStokes.Pressure.TestPathLeray
public import NavierStokes.Equations.Tracking

/-!
# The physical Galerkin limit for a fixed load
-/

@[expose] public section

open Set Filter MeasureTheory
open scoped Topology RealInnerProductSpace

noncomputable section

namespace NavierStokes.Domain

open Pressure

variable {d : ℕ} {D : Domain d} {hd : d = 2 ∨ d = 3}
    {a b ν : ℝ} {f : ℝ → D.VDual} {y : D.Velocity}
    {w : ∀ n, ℝ → D.trial n} {k : ℕ → ℕ} {u : D.Path} {v : ℝ → D.VGraph}

theorem FreeLimit.graphEnergy (h : D.FreeLimit hd ν f a b y w k u v)
    (hab : a ≤ b) (hν : 0 ≤ ν) (hf : MemLp f 2 (timeMeasure a b)) :
    D.GraphEnergyFrom u v f ν a b ∧
      ∀ᵐ s ∂timeMeasure a b, D.GraphEnergyFrom u v f ν s b := by
  refine D.free_limit_energy (φ := k) (q := fun n => w (k n))
    (fun n => h.approx (k n)) (fun _ _ => rfl) hν hf h.graph
    (fun _ ht z => (h.point z).tendsto_at ht) hab ?_ h.mass h.strong
  rw [h.initial]
  exact h.start.comp h.strict.tendsto_atTop

theorem FreeLimit.graphWeak (h : D.FreeLimit hd 1 f a b y w k u v)
    (hab : a ≤ b) (hf : MemLp f 2 (timeMeasure a b)) : GraphWeak hd v f a b := by
  refine D.graphWeak_projected_limit h.strict (F := fun _ => f) (fun _ => hf) hf ?_
    h.graph (fun n => h.uniform (k n)) h.identify h.strong
    (fun n _ hφ hs => D.free_test_projected hab (h.approx (k n)) hφ hs)
  simp only [sub_self, lpNorm_fun_zero]
  exact tendsto_const_nhds

private theorem dual_zero_mem {X : Type*} [NormedAddCommGroup X] :
    MemLp (0 : ℝ → X) 2 (timeMeasure a b) := MemLp.zero

theorem FreeLimit.lerayHopf_zero (h : D.FreeLimit hd 1 0 a b y w k u v)
    (hab : a < b) : D.LerayHopf y 0 u a b := by
  have hf : MemLp (0 : ℝ → D.VDual) 2 (timeMeasure a b) := dual_zero_mem (X := D.VDual)
  exact (h.graphWeak hab.le hf).lerayHopf_of_graph_zero h.graph.limit h.identify hab
    h.initial h.weakOn (h.graphEnergy hab.le zero_le_one hf)

theorem FreeLimit.lerayHopf_body {p : Force d} {hp : Continuous p}
    (h : D.FreeLimit hd 1 (bodyLoad D hp) a b y w k u v)
    (hab : a < b) (hf : MemLp (bodyLoad D hp) 2 (timeMeasure a b)) :
    D.LerayHopf y p u a b :=
  (h.graphWeak hab.le hf).lerayHopf_of_graph_body h.graph.limit h.identify hab
    h.initial h.weakOn (h.graphEnergy hab.le zero_le_one hf)

theorem exists_lerayHopf_zero (D : Domain d) {y : D.Velocity} (hd : d = 2 ∨ d = 3)
    (hab : a < b) (hy : y ∈ closure D.V) : ∃ u, D.LerayHopf y 0 u a b := by
  obtain ⟨_, _, u, _, h⟩ := D.free_subsequence hd hab.le zero_lt_one
    (f := 0) (dual_zero_mem (X := D.VDual)) hy
  exact ⟨u, h.lerayHopf_zero hab⟩

theorem exists_lerayHopf_body (D : Domain d) {y : D.Velocity} (hd : d = 2 ∨ d = 3)
    (hab : a < b) (hy : y ∈ closure D.V) {p : Force d} (hp : Continuous p) :
    ∃ u, D.LerayHopf y p u a b := by
  have hf : MemLp (bodyLoad D hp) 2 (timeMeasure a b) :=
    (bodyLoad_memLp D hp a b).mono_measure (Measure.restrict_mono Ioo_subset_Icc_self le_rfl)
  obtain ⟨_, _, u, _, h⟩ := D.free_subsequence hd hab.le zero_lt_one hf hy
  exact ⟨u, h.lerayHopf_body hab hf⟩

theorem localFreeOnV (D : Domain d) (hd : d = 2 ∨ d = 3) : D.LocalFreeOnV := by
  intro y hy
  obtain ⟨u, hu⟩ := D.exists_lerayHopf_zero hd zero_lt_one (subset_closure hy)
  refine ⟨1, zero_lt_one, u, ?_, hu.initial⟩
  unfold Free
  rwa [hu.initial]

end NavierStokes.Domain
