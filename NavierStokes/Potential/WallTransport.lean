module

public import NavierStokes.Potential.WallChart

/-!
# Localized translation in a flattening chart

The spatial cutoff vanishes on a neighborhood of the complement of
the chart. A parameter cutoff keeps every shifted coordinate in the
target even for parameters far from the origin.
-/

@[expose] public section

open Set Filter Metric
open scoped ContDiff Topology RealInnerProductSpace

noncomputable section

namespace NavierStokes.Domain.WallChart

variable {d : ℕ} {D : Domain d} {x n : Point d} (c : D.WallChart x n)

theorem translate_small {ρ : Point d → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    {K : Set (Point d)} (hk : IsCompact K) (hsub : K ⊆ c.e.source)
    (hoff : ∀ y ∉ K, ρ y = 0) :
    ∀ᶠ p in 𝓝 (0 : Point d), ∀ y ∈ c.e.source,
      c.e y + ρ y • wallProjection n p ∈ c.e.target := by
  have h : ∀ᶠ p in 𝓝 (0 : Point d), ∀ y ∈ K,
      c.e y + ρ y • wallProjection n p ∈ c.e.target := by
    apply hk.eventually_forall_of_forall_eventually
    intro y hy
    have hc : ContinuousAt (fun z : Point d × Point d =>
        c.e z.2 + ρ z.2 • wallProjection n z.1) (0, y) :=
      ((c.e.continuousAt (hsub hy)).comp continuousAt_snd).add
        ((hρ.continuous.continuousAt.comp continuousAt_snd).smul
          ((wallProjection n).continuous.continuousAt.comp continuousAt_fst))
    exact hc.preimage_mem_nhds (c.e.open_target.mem_nhds (by
      simpa using c.e.map_source (hsub hy)))
  filter_upwards [h] with p hp y hy
  by_cases hmem : y ∈ K
  · exact hp y hmem
  · rw [hoff y hmem, zero_smul, add_zero]
    exact c.e.map_source hy

/-- Produce a globally smooth shift in coordinates, including the two
cutoffs. At the center it is an actual translation on a product neighborhood. -/
theorem coordinate_shift :
    ∃ (A : Point d → Point d → Point d) (K : Set (Point d)),
      ContDiff ℝ ∞ A.uncurry ∧ IsCompact K ∧ K ⊆ c.e.source ∧
      (∀ y, A 0 y = 0) ∧ (∀ p, ∀ y ∉ K, A p y = 0) ∧
      (∀ p y, ⟪n, A p y⟫ = 0) ∧
      (∀ p, ∀ y ∈ c.e.source, c.e y + A p y ∈ c.e.target) ∧
      ∀ᶠ z : Point d × Point d in 𝓝 (0,x), A z.1 z.2 = wallProjection n z.1 := by
  obtain ⟨ρ, hρ, hρ₀, K, hk, hsub, hoff⟩ := wall_bump (c.e.open_source.mem_nhds c.center)
  obtain ⟨σ, hσ, hσ₀, hσb⟩ := wall_parameter_cut (c.translate_small hρ hk hsub hoff)
  refine ⟨fun p y => ρ y • wallProjection n (σ p), K, ?_, hk, hsub, ?_, ?_, ?_, hσb, ?_⟩
  · exact (hρ.comp contDiff_snd).smul ((wallProjection n).contDiff.comp (hσ.comp contDiff_fst))
  · intro y
    simp only [hσ₀.self_of_nhds, map_zero, smul_zero]
  · intro p y hy
    simp only [hoff y hy, zero_smul]
  · intro p y
    rw [real_inner_smul_right, wallProjection_orthogonal c.unit, mul_zero]
  · filter_upwards [(continuous_fst.tendsto (0,x)).eventually hσ₀,
      (continuous_snd.tendsto (0,x)).eventually hρ₀] with z hp hy
    simp only [hp, hy, one_smul]

/-- Transport a coordinate shift to the fluid domain and glue to the
identity beyond its spatial support. -/
theorem transport :
    ∃ M : D.WallMotion, ∀ᶠ z : Point d × Point d in 𝓝 (0,x),
      c.e z.2 + wallProjection n z.1 ∈ c.e.target ∧
      M.phi z.1 z.2 = c.e.symm (c.e z.2 + wallProjection n z.1) := by
  classical
  obtain ⟨A, K, hs, hk, hsub, h₀, hoff, htan, htar, heq⟩ := c.coordinate_shift
  let φ : Point d → Point d → Point d :=
    fun p y => if y ∈ c.e.source then c.e.symm (c.e y + A p y) else y
  have hfix (p y : Point d) (hy : y ∉ K) : φ p y = y := by
    by_cases h : y ∈ c.e.source
    · simp only [φ, ite_eq_left h, hoff p y hy, add_zero, c.e.left_inv h]
    · exact ite_eq_right h
  have hz (y : Point d) : φ 0 y = y := by
    by_cases h : y ∈ c.e.source
    · simp only [φ, ite_eq_left h, h₀, add_zero, c.e.left_inv h]
    · exact ite_eq_right h
  have hmem (p y : Point d) : φ p y ∈ D.carrier ↔ y ∈ D.carrier := by
    by_cases h : y ∈ c.e.source
    · have ht := htar p y h
      simp only [φ, ite_eq_left h]
      apply c.level _ (c.e.map_target ht) _ h
      rw [c.e.right_inv ht, inner_add_right, htan, add_zero]
    · rw [hfix p y (fun hy => h (hsub hy))]
  have hc : ContDiff ℝ ∞ φ.uncurry := by
    apply contDiff_iff_contDiffAt.mpr
    rintro ⟨p,y⟩
    by_cases h : y ∈ c.e.source
    · have ht := htar p y h
      have hd : ContDiffAt ℝ ∞ (fun z : Point d × Point d => c.e z.2 + A z.1 z.2) (p,y) :=
        ((c.smooth.contDiffAt (c.e.open_source.mem_nhds h)).comp _ contDiffAt_snd).add
          hs.contDiffAt
      refine ((c.smooth_inv.contDiffAt (c.e.open_target.mem_nhds ht)).comp
        (f := fun z : Point d × Point d => c.e z.2 + A z.1 z.2) (p,y) hd).congr_of_eventuallyEq ?_
      filter_upwards [(continuous_snd.tendsto (p,y)).eventually
        (eventually_mem_set.mpr (c.e.open_source.mem_nhds h))] with z hz'
      exact ite_eq_left hz'
    · have hy : y ∈ Kᶜ := fun hy => h (hsub hy)
      refine contDiffAt_snd.congr_of_eventuallyEq ?_
      filter_upwards [(continuous_snd.tendsto (p,y)).eventually
        (eventually_mem_set.mpr (hk.isClosed.isOpen_compl.mem_nhds hy))] with z hz'
      exact hfix z.1 z.2 hz'
  obtain ⟨M, hM⟩ := WallMotion.of_compact_support hc hz hk hfix hmem
  refine ⟨M, ?_⟩
  filter_upwards [heq, (continuous_snd.tendsto (0,x)).eventually
    (eventually_mem_set.mpr (c.e.open_source.mem_nhds c.center))] with z he hy
  rw [← he, hM]
  exact ⟨htar _ _ hy, ite_eq_left hy⟩

end NavierStokes.Domain.WallChart
