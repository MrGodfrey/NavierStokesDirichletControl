module

public import NavierStokes.Energy.TimeModulus
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Compactness of all mass pairings on a compact time interval

Arzelà–Ascoli is applied on the product of the time interval and the
closure of the embedded test ball. This produces a single sequence that
is uniformly Cauchy on all tests and all times.
-/

@[expose] public section

open Set Filter Topology Metric
open scoped RealInnerProductSpace

namespace NavierStokes.Energy.Galerkin

private theorem scalar_ascoli {X : Type*} [MetricSpace X] [CompactSpace X]
    (F : ℕ → X → ℝ) (hF : UniformEquicontinuous F)
    {M : ℝ} (hb : ∀ n x, |F n x| ≤ M) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
      ∀ x, dist (F (φ m) x) (F (φ n) x) < ε := by
  let f : ℕ → BoundedContinuousFunction X ℝ := fun n =>
    BoundedContinuousFunction.mkOfCompact ⟨F n, (hF.uniformContinuous n).continuous⟩
  have heq : UniformEquicontinuous ((↑) : range f → X → ℝ) := by
    rw [Metric.uniformEquicontinuous_iff] at hF ⊢
    intro ε hε
    obtain ⟨δ, hδ, h⟩ := hF ε hε
    refine ⟨δ, hδ, fun x y hxy => ?_⟩
    rintro ⟨_, n, rfl⟩
    exact h x y hxy n
  have hcomp := BoundedContinuousFunction.arzela_ascoli (Icc (-M) M) isCompact_Icc
    (range f) (by rintro _ x ⟨n, rfl⟩; exact abs_le.mp (hb n x)) heq.equicontinuous
  obtain ⟨g, _, φ, hφ, hg⟩ := hcomp.isSeqCompact (x := f)
    (fun n => subset_closure (mem_range_self n))
  refine ⟨φ, hφ, fun ε hε => ?_⟩
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hg.cauchySeq ε hε
  exact ⟨N, fun m hm n hn x =>
    lt_of_le_of_lt (BoundedContinuousFunction.dist_coe_le_dist
      (f := f (φ m)) (g := f (φ n)) x) (hN m hm n hn)⟩

variable {V H : Type*} [NormedAddCommGroup V] [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] {j : V → H} {a b M : ℝ} {U : ℕ → ℝ → H}

def PairingCauchy (j : V → H) (U : ℕ → ℝ → H) (a b : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, ∀ t ∈ Icc a b, ∀ z : V, ‖z‖ ≤ 1 →
    dist ⟪j z, U m t⟫ ⟪j z, U n t⟫ < ε

private theorem pairing_dist (x y z : H) :
    dist ⟪x, z⟫ ⟪y, z⟫ ≤ dist x y * ‖z‖ := by
  rw [Real.dist_eq, ← inner_sub_left, dist_eq_norm]
  exact abs_real_inner_le_norm _ _

theorem PairingEquicontinuous.ascoli (h : PairingEquicontinuous j U a b)
    (hc : IsCompact (closure (j '' closedBall (0 : V) 1)))
    (hM : 0 ≤ M) (hb : ∀ n t, t ∈ Icc a b → ‖U n t‖ ≤ M) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ PairingCauchy j (U ∘ φ) a b := by
  let S := j '' closedBall (0 : V) 1
  let K := closure S
  let X := Icc a b × K
  let : CompactSpace K := isCompact_iff_compactSpace.mp hc
  let F : ℕ → X → ℝ := fun n p => ⟪p.2.val, U n p.1.val⟫
  obtain ⟨R, hR⟩ := hc.exists_bound_of_continuousOn (continuousOn_id (α := H))
  have hbF (n : ℕ) (p : X) : |F n p| ≤ R * M :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul (hR _ p.2.property)
      (hb _ _ p.1.property) (norm_nonneg _) ((norm_nonneg _).trans (hR _ p.2.property)))
  have hF : UniformEquicontinuous F := by
    refine Metric.uniformEquicontinuous_iff.mpr fun ε hε => ?_
    obtain ⟨δ, hδ, hk⟩ := h (ε / 2) (half_pos hε)
    refine ⟨min δ (ε / 2 / (M + 1)), by positivity, fun p q hpq n => ?_⟩
    rw [Prod.dist_eq, max_lt_iff] at hpq
    let g := fun z : H => dist ⟪z, U n p.1.val⟫ ⟪z, U n q.1.val⟫
    have hg : Continuous g :=
      (continuous_id.inner continuous_const).dist (continuous_id.inner continuous_const)
    have hsub : S ⊆ {z | g z ≤ ε / 2} := by
      rintro _ ⟨z, hz, rfl⟩
      exact (hk n _ _ p.1.property q.1.property (lt_min_iff.mp hpq.1).1 z
        (mem_closedBall_zero_iff.mp hz)).le
    have h₁ : g p.2.val ≤ ε / 2 :=
      closure_minimal hsub (isClosed_le hg continuous_const) p.2.property
    have h₂ : dist p.2.val q.2.val * M < ε / 2 := by
      have hdist : dist p.2.val q.2.val < ε / 2 / (M + 1) := (lt_min_iff.mp hpq.2).2
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_right zero_le_one) dist_nonneg)
        ((lt_div_iff₀ (by positivity : 0 < M + 1)).mp hdist)
    refine (dist_triangle _ ⟪p.2.val, U n q.1.val⟫ _).trans_lt ?_
    have h₃ := (pairing_dist p.2.val q.2.val (U n q.1.val)).trans_lt
      ((mul_le_mul_of_nonneg_left (hb n _ q.1.property) dist_nonneg).trans_lt h₂)
    exact (add_lt_add_of_le_of_lt h₁ h₃).trans_eq (add_halves ε)
  obtain ⟨φ, hφ, hs⟩ := scalar_ascoli F hF hbF
  refine ⟨φ, hφ, fun ε hε => ?_⟩
  obtain ⟨N, hN⟩ := hs ε hε
  exact ⟨N, fun m hm n hn t ht z hz =>
    hN m hm n hn (⟨t, ht⟩, ⟨j z, subset_closure ⟨z, mem_closedBall_zero_iff.mpr hz, rfl⟩⟩)⟩

end NavierStokes.Energy.Galerkin
