module

public import NavierStokes.Energy.GalerkinBalance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Finite-dimensional data for a compactly embedded pair

Package the lift, projected initial data, and convergence together. The embedding
appearing in the reconstruction statement is the underlying function, so the
record also applies to Sobolev graphs with their inherited scalar actions.
-/

@[expose] public section

open Set Filter Topology Metric

namespace NavierStokes.Energy.Galerkin

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

structure Frame (j : V → H) where
  space : ℕ → Submodule ℝ H
  finite : ∀ n, FiniteDimensional ℝ (space n)
  J : ∀ n, space n →L[ℝ] V
  data : ∀ n, H → space n
  image : ∀ n x, j (J n x) = x
  data_zero : ∀ n, data n 0 = 0
  data_norm : ∀ n x, ‖data n x‖ ≤ ‖x‖
  orth : ∀ n x (y : space n), inner ℝ (x - (data n x : H)) (y : H) = 0
  error : ∀ n u, ‖j u - (data n (j u) : H)‖ ^ 2 ≤ ‖u‖ ^ 2 / ((n : ℝ) + 1)
  norm : ∀ n u, ‖J n (data n (j u))‖ ≤ ‖u‖
  dense : ∀ u, Tendsto (fun n => J n (data n (j u))) atTop (𝓝 u)
  approx : ∀ y ∈ closure (range j), Tendsto (fun n => (data n y : H)) atTop (𝓝 y)

variable [CompleteSpace V] [CompleteSpace H] {i : V →L[ℝ] H}

noncomputable def makeFrame (hc : IsCompactOperator i) (hi : Function.Injective i) :
    Frame i := by
  refine ⟨stageH i, finite_stageH hc, lift hc hi, datum hc, lift_image hc hi,
    datum_zero hc, ?_, fun n x y => projectH_orthogonal hc n x y.property,
    ambient_tail_le hc hi, ?_, ?_, ?_⟩
  · intro n x
    let := finite_stageH hc n
    exact (stageH i n).norm_starProjection_apply_le x
  · intro n u
    rw [lift_datum]
    let := finite_stageV hc n
    exact (stageV i n).norm_starProjection_apply_le u
  · intro u
    simp only [lift_datum]
    exact projectV_tendsto hc hi u
  · intro y hy
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    obtain ⟨_, ⟨u, rfl⟩, hu⟩ := Metric.mem_closure_iff.mp hy (ε / 4) (by positivity)
    have h := (i.continuous.tendsto u).comp (projectV_tendsto hc hi u)
    filter_upwards [Metric.tendsto_nhds.mp h (ε / 2) (half_pos hε)] with n hn
    change dist (i (projectV hc n u)) (i u) < ε / 2 at hn
    rw [← project_compat, dist_comm] at hn
    rw [dist_comm]
    refine (contraction_error (projectH hc n) (projectH_contraction hc n) y (i u)).trans_lt ?_
    linarith only [hu, hn]

open MeasureTheory
open scoped RealInnerProductSpace

namespace Frame

variable {j : V → H} (r : Frame j) {a b ν : ℝ} {P : Dynamics V}
    {f : ℝ → V} {n : ℕ} {x : H} {u : ℝ → r.space n}

noncomputable def field (P : Dynamics V) (ν : ℝ) (f : ℝ → V) (n : ℕ)
    (t : ℝ) (x : r.space n) : r.space n := by
  letI := r.finite n
  exact ((P.pull (r.J n)).viscous ν (gram (r.J n))).field t x +
    ContinuousLinearMap.adjoint (r.J n) (f t)

omit [CompleteSpace H] in
theorem solve (hab : a ≤ b) (h : P.Regular a b) (hQ : P.Cancel a b)
    (ν : ℝ) (hf : MemLp f 2 (volume.restrict (Icc a b))) (n : ℕ) (x : H) :
    ∃ u, SolvesAE (r.field P ν f n) a b (r.data n x) u ∧
      ∀ v, SolvesAE (r.field P ν f n) a b (r.data n x) v → EqOn u v (Icc a b) := by
  let := r.finite n
  exact ((h.pull (r.J n)).viscous ν (gram (r.J n))).solve_L2 hab _ (hQ.pull (r.J n))
    (hf.continuousLinearMap_comp (ContinuousLinearMap.adjoint (r.J n)))

omit [CompleteSpace H] in
theorem test (hu : SolvesAE (r.field P ν f n) a b (r.data n x) u) :
    ∀ᵐ t, t ∈ Icc a b → ∀ z : r.space n, HasDerivAt (fun s => ⟪z, u s⟫)
      (⟪r.J n z, P.field t (r.J n (u t))⟫ -
        ν * ⟪r.J n z, r.J n (u t)⟫ + ⟪r.J n z, f t⟫) t := by
  let := r.finite n
  filter_upwards [hu.deriv] with t ht hm z
  have h := (hasDerivAt_const t z).inner ℝ (ht (Icc_subset_uIcc hm))
  rw [inner_zero_left, add_zero, field, inner_add_right, Dynamics.pull_test,
    ContinuousLinearMap.adjoint_inner_right] at h
  exact h

omit [CompleteSpace H] in
theorem deriv_L2 (hu : SolvesAE (r.field P ν f n) a b (r.data n x) u)
    (hp : P.Regular a b) (hf : MemLp f 2 (volume.restrict (Icc a b))) :
    MemLp (deriv u) 2 (volume.restrict (Icc a b)) := by
  let := r.finite n
  exact SolvesAE.deriv_L2 hu ((hp.pull (r.J n)).viscous ν (gram (r.J n)))
    (hf.continuousLinearMap_comp (ContinuousLinearMap.adjoint (r.J n)))

end Frame

end NavierStokes.Energy.Galerkin
