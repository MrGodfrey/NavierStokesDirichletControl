module

public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Tactic.Linarith

/-!
# Uniform Galerkin tails for compact embeddings

For the mixed and lifting phases of the boundary argument we need small
projection errors in the ambient norm, uniformly on bounded sets of test
vectors. The contractions act on the ambient space only. The finite net
is chosen inside the image, so pointwise convergence on that image suffices.
-/

@[expose] public section

open Filter Topology Metric

namespace NavierStokes.Energy

variable {W J : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup J] [NormedSpace ℝ J]

/-- Transfer an error bound from a net point to a nearby vector. -/
theorem contraction_error (T : J →L[ℝ] J) (hT : ‖T‖ ≤ 1) (x y : J) :
    dist x (T x) ≤ dist y (T y) + 2 * dist x y := by
  have hxy : dist (T y) (T x) ≤ dist x y := by
    refine (T.dist_le_opNorm y x).trans ?_
    rw [dist_comm y x]
    exact (mul_le_mul_of_nonneg_right hT dist_nonneg).trans_eq (one_mul _)
  exact (dist_triangle4 x y (T y) (T x)).trans (by linarith only [hxy])

variable (I : W →L[ℝ] J) (P : ℕ → J →L[ℝ] J)

/-- Increasing test spaces with dense union suffice for convergence on the
image. The maps only need to fix the corresponding image subspaces. -/
theorem tendsto_of_dense_galerkin (hP : ∀ k, ‖P k‖ ≤ 1)
    (V : ℕ → Submodule ℝ W) (hmono : Monotone V) (hdense : Dense (⋃ k, (V k : Set W)))
    (hfix : ∀ k, ∀ w ∈ V k, P k (I w) = I w) (w : W) :
    Tendsto (fun k => P k (I w)) atTop (𝓝 (I w)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨δ, hδ, hI⟩ := Metric.continuousAt_iff.mp (I.continuous.continuousAt (x := w))
    (ε / 2) (half_pos hε)
  obtain ⟨v, hv, hdist⟩ := Metric.mem_closure_iff.mp (hdense w) δ hδ
  obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hv
  have hnear : dist (I w) (I v) < ε / 2 := by
    rw [dist_comm]
    exact hI (by rwa [dist_comm])
  filter_upwards [eventually_ge_atTop n] with k hk
  rw [dist_comm]
  refine (contraction_error (P k) (hP k) (I w) (I v)).trans_lt ?_
  rw [hfix k v (hmono hk hn), dist_self]
  linarith only [hnear]

/-- A pointwise limit of contractions approaching the identity on a totally
bounded set is uniform there. No condition is imposed off that set. -/
theorem uniform_on_totallyBounded (hP : ∀ k, ‖P k‖ ≤ 1) {s : Set J} (hs : TotallyBounded s)
    (hlim : ∀ y ∈ s, Tendsto (fun k => P k y) atTop (𝓝 y)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∀ x ∈ s, dist x (P k x) < ε := by
  obtain ⟨t, hts, hfin, hcover⟩ := Metric.finite_approx_of_totallyBounded hs
    (ε / 4) (by linarith only [hε])
  have he : ∀ᶠ k in atTop, ∀ y ∈ t, dist (P k y) y < ε / 2 :=
    hfin.eventually_all.mpr fun y hy =>
      Metric.tendsto_nhds.mp (hlim y (hts hy)) (ε / 2) (half_pos hε)
  filter_upwards [he] with k hk
  intro x hx
  obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.mp (hcover hx)
  refine (contraction_error (P k) (hP k) x y).trans_lt ?_
  rw [dist_comm y (P k y)]
  linarith only [Metric.mem_ball.mp hxy, hk y hy]

/-- The tail of the embedded operator is small in operator norm. -/
theorem compact_tails_opNorm (hI : IsCompact (closure (I '' closedBall (0 : W) 1)))
    (hP : ∀ k, ‖P k‖ ≤ 1) (hlim : ∀ w, Tendsto (fun k => P k (I w)) atTop (𝓝 (I w)))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, ‖I - (P k).comp I‖ ≤ ε := by
  have hs : TotallyBounded (I '' closedBall (0 : W) 1) :=
    hI.totallyBounded.subset subset_closure
  have he := uniform_on_totallyBounded P hP hs
    (by rintro _ ⟨w, _, rfl⟩; exact hlim w) hε
  filter_upwards [he] with k hk
  refine ContinuousLinearMap.opNorm_le_of_unit_norm hε.le fun x hx => ?_
  have hmem : x ∈ closedBall (0 : W) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right, hx]
  have hb := hk (I x) ⟨x, hmem, rfl⟩
  rw [dist_eq_norm] at hb
  exact hb.le

/-- A single cutoff works simultaneously for every vector and every later
Galerkin index. Completeness of the spaces is unnecessary. -/
theorem compact_tails (hI : IsCompact (closure (I '' closedBall (0 : W) 1)))
    (hP : ∀ k, ‖P k‖ ≤ 1) (hlim : ∀ w, Tendsto (fun k => P k (I w)) atTop (𝓝 (I w)))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ w : W, ‖I w - P k (I w)‖ ≤ ε * ‖w‖ := by
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.mp (compact_tails_opNorm I P hI hP hlim hε)
  refine ⟨k₀, fun k hk w => ?_⟩
  exact ((I - (P k).comp I).le_opNorm w).trans
    (mul_le_mul_of_nonneg_right (hk₀ k hk) (norm_nonneg w))

/-- In particular the finite-rank approximations from a dense Galerkin
exhaustion converge in operator norm. Finiteness is only needed elsewhere,
for compactness of the projected trajectories. -/
theorem tendsto_galerkin_comp (hI : IsCompact (closure (I '' closedBall (0 : W) 1)))
    (hP : ∀ k, ‖P k‖ ≤ 1) (V : ℕ → Submodule ℝ W) (hmono : Monotone V)
    (hdense : Dense (⋃ k, (V k : Set W))) (hfix : ∀ k, ∀ w ∈ V k, P k (I w) = I w) :
    Tendsto (fun k => (P k).comp I) atTop (𝓝 I) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hlim := tendsto_of_dense_galerkin I P hP V hmono hdense hfix
  filter_upwards [compact_tails_opNorm I P hI hP hlim (half_pos hε)] with k hk
  rw [dist_comm, dist_eq_norm]
  exact hk.trans_lt (half_lt_self hε)

end NavierStokes.Energy
