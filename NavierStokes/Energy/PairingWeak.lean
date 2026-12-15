module

public import NavierStokes.Energy.PairingAscoli
import NavierStokes.Energy.WeakSubsequence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Weak convergence at every time from uniform convergence on the test ball

No density of the image in the ambient space is required. Arbitrary mass
tests are projected onto the closed span of the image before approximation.
-/

@[expose] public section

open Set Filter Topology Metric
open scoped RealInnerProductSpace

namespace NavierStokes.Energy.Galerkin

variable {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {i : V →L[ℝ] H} {U : ℕ → ℝ → H} {a b M : ℝ}

/-- Uniformly small dual change on the test ball, rescaled to arbitrary tests. -/
theorem PairingCauchy.scaled (h : PairingCauchy i U a b) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, ∀ t ∈ Icc a b, ∀ z : V,
      |⟪i z, U m t - U n t⟫| ≤ ε * ‖z‖ := by
  obtain ⟨N, hN⟩ := h ε hε
  refine ⟨N, fun m hm n hn t ht z => ?_⟩
  by_cases hz : z = 0
  · simp [hz]
  have hpos := norm_pos_iff.mpr hz
  have hu : ‖‖z‖⁻¹ • z‖ ≤ 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']
  have he := hN m hm n hn t ht _ hu
  rw [Real.dist_eq, ← inner_sub_right, map_smul, real_inner_smul_left,
    abs_mul, abs_of_pos (inv_pos.mpr hpos), ← div_eq_inv_mul] at he
  exact ((div_lt_iff₀ hpos).mp he).le

variable [CompleteSpace H]

theorem PairingCauchy.mass (h : PairingCauchy i U a b)
    (hr : ∀ n t, t ∈ Icc a b → U n t ∈ range i)
    (hM : 0 ≤ M) (hb : ∀ n t, t ∈ Icc a b → ‖U n t‖ ≤ M)
    (z : H) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, ∀ t ∈ Icc a b, dist ⟪z, U m t⟫ ⟪z, U n t⟫ < ε := by
  let S := (LinearMap.range i.toLinearMap).topologicalClosure
  let p := S.starProjection z
  have hp : p ∈ closure (range i) := by
    have hp' : p ∈ S := S.starProjection_apply_mem z
    rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe] at hp'
    exact hp'
  obtain ⟨_, ⟨x, rfl⟩, hx⟩ := Metric.mem_closure_iff.mp hp
    (ε / 2 / (2 * M + 1)) (by positivity)
  have hh : dist p (i x) * (2 * M) < ε / 2 := by
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right zero_le_one) dist_nonneg)
      ((lt_div_iff₀ (by positivity : 0 < 2 * M + 1)).mp hx)
  obtain ⟨N, hN⟩ := h.scaled (by positivity : 0 < ε / 2 / (‖x‖ + 1))
  refine ⟨N, fun m hm n hn t ht => ?_⟩
  let w := U m t - U n t
  have hw : w ∈ S := S.sub_mem
    ((LinearMap.range i.toLinearMap).le_topologicalClosure (hr m t ht))
    ((LinearMap.range i.toLinearMap).le_topologicalClosure (hr n t ht))
  have he : ⟪z, w⟫ = ⟪p, w⟫ := by
    have h₀ := Submodule.starProjection_inner_eq_zero z w hw
    rwa [inner_sub_left, sub_eq_zero] at h₀
  have hw' : ‖w‖ ≤ 2 * M := by
    rw [two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (hb m t ht) (hb n t ht))
  have h₁ : |⟪p - i x, w⟫| < ε / 2 := by
    rw [dist_eq_norm] at hh
    exact (abs_real_inner_le_norm _ _).trans_lt
      ((mul_le_mul_of_nonneg_left hw' (norm_nonneg _)).trans_lt hh)
  have h₂ : |⟪i x, w⟫| ≤ ε / 2 := by
    refine (hN m hm n hn t ht x).trans ?_
    exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one)
      (by positivity : 0 ≤ ε / 2 / (‖x‖ + 1))).trans_eq (div_mul_cancel₀ _ (by positivity))
  rw [Real.dist_eq, ← inner_sub_right, he]
  rw [inner_sub_left] at h₁
  have he' := abs_add_le (⟪p, w⟫ - ⟪i x, w⟫) ⟪i x, w⟫
  rw [sub_add_cancel] at he'
  exact he'.trans_lt ((add_lt_add_of_lt_of_le h₁ h₂).trans_eq (add_halves ε))

theorem PairingCauchy.weakLimit (h : PairingCauchy i U a b)
    (hr : ∀ n t, t ∈ Icc a b → U n t ∈ range i)
    (hM : 0 ≤ M) (hb : ∀ n t, t ∈ Icc a b → ‖U n t‖ ≤ M) :
    ∃ u : ℝ → H, ∀ z : H,
      TendstoUniformlyOn (fun n t => ⟪z, U n t⟫) (fun t => ⟪z, u t⟫) atTop (Icc a b) := by
  have hpoint (t : ℝ) : ∃ y : H, t ∈ Icc a b → ∀ z : H,
      Tendsto (fun n => ⟪z, U n t⟫) atTop (𝓝 ⟪z, y⟫) := by
    by_cases ht : t ∈ Icc a b
    · obtain ⟨φ, y, hφ, hy⟩ := hilbert_weak_subseq (fun n => U n t) (fun n => hb n t ht)
      refine ⟨y, fun _ z => tendsto_nhds_of_cauchySeq_of_subseq ?_ hφ.tendsto_atTop (hy z)⟩
      refine Metric.cauchySeq_iff.mpr fun ε hε => ?_
      obtain ⟨N, hN⟩ := h.mass hr hM hb z hε
      exact ⟨N, fun m hm n hn => hN _ hm _ hn t ht⟩
    · exact ⟨0, fun ht' => (ht ht').elim⟩
  choose u hu using hpoint
  refine ⟨u, fun z => Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_⟩
  obtain ⟨N, hN⟩ := h.mass hr hM hb z (half_pos hε)
  filter_upwards [eventually_ge_atTop N] with n hn t ht
  refine lt_of_le_of_lt (le_of_tendsto ((hu t ht z).dist tendsto_const_nhds) ?_)
    (half_lt_self hε)
  filter_upwards [eventually_ge_atTop N] with m hm using (hN m hm n hn t ht).le

end NavierStokes.Energy.Galerkin
