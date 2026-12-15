module

public import NavierStokes.Energy.GraphTestStage
public import NavierStokes.Energy.GraphTestLimit
public import NavierStokes.Pressure.TestPath
import Mathlib.Tactic.NormNum

/-!
# The Galerkin limit satisfies the physical graph equation

The loads may vary with the stage and converge strongly in L²(time; V').
-/

@[expose] public section

open Set Filter MeasureTheory
open scoped Topology RealInnerProductSpace ContDiff

noncomputable section

namespace NavierStokes.Domain

open Energy

variable {d : ℕ} (D : Domain d) {a b : ℝ} {hd : d = 2 ∨ d = 3}
    {u : D.Path} {v : ℝ → D.VGraph} {y : ℕ → ℝ → D.VGraph}

theorem strong_graph_bulk_of_ae
    (he : (fun t => D.VEmbed (v t)) =ᵐ[timeMeasure a b] u)
    (ht : Tendsto (fun n => lpNorm (fun t => D.VEmbed (y n t) - u t) 2 (timeMeasure a b))
      atTop (𝓝 0)) :
    Tendsto (fun n => lpNorm (fun t => D.VEmbed (y n t) - D.VEmbed (v t)) 2 (timeMeasure a b))
      atTop (𝓝 0) := by
  refine ht.congr' (Eventually.of_forall fun n => ?_)
  apply congrArg ENNReal.toReal
  apply eLpNorm_congr_ae
  filter_upwards [he] with t h
  rw [h]

private theorem dual_one_of_two {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {μ : Measure ℝ} [IsFiniteMeasure μ] {F : ℕ → ℝ → StrongDual ℝ X} {f : ℝ → StrongDual ℝ X}
    (hF : ∀ n, MemLp (F n) 2 μ) (hf : MemLp f 2 μ)
    (ht : Tendsto (fun n => lpNorm (fun t => F n t - f t) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun n => lpNorm (fun t => F n t - f t) 1 μ) atTop (𝓝 0) :=
  lpNorm_one_tendsto_of_two (X := StrongDual ℝ X) (f := fun n t => F n t - f t)
    (μ := μ) (fun n => (hF n).sub hf) ht

private theorem dual_mem_one {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {μ : Measure ℝ} [IsFiniteMeasure μ] {f : ℝ → StrongDual ℝ X}
    (hf : MemLp f 2 μ) : MemLp f 1 μ := hf.mono_exponent (by norm_num)

private theorem continuous_meas {X : Type*} [NormedAddCommGroup X]
    {μ : Measure ℝ} {f : ℝ → X} (hf : Continuous f) : AEStronglyMeasurable f μ :=
  hf.aestronglyMeasurable

set_option maxHeartbeats 450000 in
theorem graphWeak_projected_limit
    {k : ℕ → ℕ} (hk : StrictMono k)
    {F : ℕ → ℝ → D.VDual} {f : ℝ → D.VDual}
    (hF : ∀ n, MemLp (F n) 2 (timeMeasure a b)) (hf : MemLp f 2 (timeMeasure a b))
    (hforce : Tendsto (fun n => lpNorm (fun t => F n t - f t) 2 (timeMeasure a b))
      atTop (𝓝 0))
    (hy : WeakL2 (timeMeasure a b) atTop y v)
    {C : ℝ} (hC : ∀ n, lpNorm (y n) 2 (timeMeasure a b) ≤ C)
    (he : (fun t => D.VEmbed (v t)) =ᵐ[timeMeasure a b] u)
    (ht : Tendsto (fun n => lpNorm (fun t => D.VEmbed (y n t) - u t) 2 (timeMeasure a b))
      atTop (𝓝 0))
    (hstage : ∀ n (φ : ℝ → D.VGraph), ContDiff ℝ ∞ φ → tsupport φ ⊆ Ioo a b →
      (∫ t, ⟪D.VEmbed (deriv φ t), D.VEmbed (y n t)⟫ +
        (-1 * ⟪(φ t).val.snd, (y n t).val.snd⟫ -
          D.trilinear hd (y n t) (y n t) (D.graphProjection (k n) (φ t)) +
          F n t (D.graphProjection (k n) (φ t))) ∂timeMeasure a b) = 0) :
    Pressure.GraphWeak hd v f a b := by
  intro φ hφ hc hs
  obtain ⟨R, hR⟩ := hφ.continuous.bounded_above_of_compact_support hc
  have hm : MemLp φ 2 (timeMeasure a b) := hφ.continuous.memLp_of_hasCompactSupport hc
  have hdφ : MemLp (deriv φ) 2 (timeMeasure a b) :=
    (hφ.continuous_deriv (by simp)).memLp_of_hasCompactSupport hc.deriv
  have tq := D.trilinear_path_tendsto hd hy.mem hy.limit hC (D.strong_graph_bulk_of_ae he ht)
  have tf := dual_one_of_two (X := D.VGraph) hF hf hforce
  have hq : ∀ n, MemLp (fun t => D.trilinear hd (y n t) (y n t)) 1 (timeMeasure a b) :=
    fun n => D.trilinear_path_memLp hd (hy.mem n) (hy.mem n)
  have hr := D.trilinear_path_memLp hd hy.limit hy.limit
  have hz : ∀ n, MemLp (F n) 1 (timeMeasure a b) := fun n => dual_mem_one (X := D.VGraph) (hF n)
  have hz' : MemLp f 1 (timeMeasure a b) := dual_mem_one (X := D.VGraph) hf
  have hfull := projected_test_limit (X := D.VGraph) (H := D.Velocity) (G := D.Derivs (Point d))
    (μ := timeMeasure a b) (l := atTop) (φ := φ) (ψ := deriv φ) (y := y) (u := v)
    D.massInclusion D.graphDerivative hy hm hdφ
    (F := F) (f := f)
    hz hz' tf
    (C := fun n t => D.trilinear hd (y n t) (y n t))
    (c := fun t => D.trilinear hd (v t) (v t))
    hq hr tq
    (w := fun n t => D.graphProjection (k n) (φ t)) (R := R)
    (fun n => continuous_meas ((D.graphProjection (k n)).continuous.comp hφ.continuous))
    (fun n => Eventually.of_forall fun t => (D.graphProjection_le (k n) (φ t)).trans (hR t))
    (Eventually.of_forall hR)
    (Eventually.of_forall fun t => (D.graphProjection_tendsto (φ t)).comp hk.tendsto_atTop)
    (fun n => hstage n φ hφ hs)
  exact hfull

end NavierStokes.Domain
