module

public import NavierStokes.Energy.NonlinearLimit

/-!
# Passing to the limit with time-dependent Galerkin tests

The dual loads converge in L¹. Test functions may vary with the index
and need only converge almost everywhere with a uniform bound.
-/

@[expose] public section

open MeasureTheory Filter
open scoped Topology ENNReal

noncomputable section

namespace NavierStokes.Energy

variable {α X : Type*} [MeasurableSpace α] {μ : Measure α}
  [NormedAddCommGroup X] {ι : Type*} {l : Filter ι}

/-- Conversion between estimates for representatives and the norm
topology on the actual Lᵖ space. -/
theorem tendsto_toLp_iff {p : ℝ≥0∞} [Fact (1 ≤ p)] {F : ι → α → X} {g : α → X}
    (hF : ∀ i, MemLp (F i) p μ) (hg : MemLp g p μ) :
    Tendsto (fun i => (hF i).toLp _) l (𝓝 (hg.toLp _)) ↔
      Tendsto (fun i => lpNorm (fun t => F i t - g t) p μ) l (𝓝 0) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp only [← MemLp.toLp_sub, Lp.norm_toLp]
  rfl

variable [NormedSpace ℝ X] {g : α → StrongDual ℝ X} {z : α → X} {R : ℝ}

theorem dual_tendsto_toLp {F : ι → α → StrongDual ℝ X}
    (hF : ∀ i, MemLp (F i) 1 μ) (hg : MemLp g 1 μ)
    (ht : Tendsto (fun i => lpNorm (fun t => F i t - g t) 1 μ) l (𝓝 0)) :
    Tendsto (fun i => (hF i).toLp _) l (𝓝 (hg.toLp _)) :=
  (tendsto_toLp_iff (X := StrongDual ℝ X) hF hg).mpr ht

theorem pairing_integrable (hg : MemLp g 1 μ)
    (hz : AEStronglyMeasurable z μ) (hR : ∀ᵐ t ∂μ, ‖z t‖ ≤ R) :
    Integrable (fun t => g t (z t)) μ := by
  have hc : Continuous (fun p : StrongDual ℝ X × X => p.1 p.2) :=
    continuous_fst.clm_apply continuous_snd
  refine ((memLp_one_iff_integrable.mp hg).norm.const_mul R).mono'
    (hc.comp_aestronglyMeasurable (f := fun t => (g t, z t))
      (hg.aestronglyMeasurable.prodMk hz)) ?_
  filter_upwards [hR] with t ht
  rw [mul_comm]
  exact ((g t).le_opNorm _).trans (mul_le_mul_of_nonneg_left ht (norm_nonneg _))

theorem pairing_integral_le (hg : MemLp g 1 μ) (hR : ∀ᵐ t ∂μ, ‖z t‖ ≤ R) :
    ‖∫ t, g t (z t) ∂μ‖ ≤ R * lpNorm g 1 μ := by
  rw [lpNorm_one_eq_integral_norm hg.aestronglyMeasurable, ← integral_const_mul]
  refine norm_integral_le_of_norm_le ((memLp_one_iff_integrable.mp hg).norm.const_mul R) ?_
  filter_upwards [hR] with t ht
  rw [mul_comm]
  exact ((g t).le_opNorm _).trans (mul_le_mul_of_nonneg_left ht (norm_nonneg _))

theorem pairing_tendsto [l.IsCountablyGenerated]
    {F : ι → α → StrongDual ℝ X} (hF : ∀ i, MemLp (F i) 1 μ) (hg : MemLp g 1 μ)
    (ht : Tendsto (fun i => lpNorm (fun t => F i t - g t) 1 μ) l (𝓝 0))
    {w : ι → α → X} (hw : ∀ i, AEStronglyMeasurable (w i) μ)
    (hR : ∀ i, ∀ᵐ t ∂μ, ‖w i t‖ ≤ R)
    (hz : ∀ᵐ t ∂μ, Tendsto (fun i => w i t) l (𝓝 (z t))) :
    Tendsto (fun i => ∫ t, F i t (w i t) ∂μ) l (𝓝 (∫ t, g t (z t) ∂μ)) := by
  have h₁ : Tendsto (fun i => ∫ t, g t (w i t) ∂μ) l (𝓝 (∫ t, g t (z t) ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun t => R * ‖g t‖)
      (Eventually.of_forall fun i => (pairing_integrable hg (hw i) (hR i)).aestronglyMeasurable)
      (Eventually.of_forall fun i => ?_) ((memLp_one_iff_integrable.mp hg).norm.const_mul R) ?_
    · filter_upwards [hR i] with t h
      rw [mul_comm]
      exact ((g t).le_opNorm _).trans (mul_le_mul_of_nonneg_left h (norm_nonneg _))
    · filter_upwards [hz] with t h
      exact ((g t).continuous.tendsto _).comp h
  have h₂ : Tendsto (fun i => ∫ t, (F i t - g t) (w i t) ∂μ) l (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simp only [sub_zero]
    refine squeeze_zero (fun _ => norm_nonneg _)
      (fun i => pairing_integral_le ((hF i).sub hg) (hR i)) ?_
    simpa only [mul_zero] using (tendsto_const_nhds (x := R)).mul ht
  rw [← zero_add (∫ t, g t (z t) ∂μ)]
  refine (h₂.add h₁).congr' (Eventually.of_forall fun i => ?_)
  simp only [_root_.sub_apply]
  rw [integral_sub (pairing_integrable (hF i) (hw i) (hR i))
    (pairing_integrable hg (hw i) (hR i)), sub_add_cancel]

end NavierStokes.Energy

namespace NavierStokes.Domain

variable {d : ℕ} (D : Domain d) (hd : d = 2 ∨ d = 3)
    {α : Type*} [MeasurableSpace α] {μ : Measure α} {ι : Type*} {l : Filter ι}
    {u : ι → α → D.VGraph} {v : α → D.VGraph}
    (hu : ∀ i, MemLp (u i) 2 μ) (hv : MemLp v 2 μ)
    {C : ℝ} (hC : ∀ i, lpNorm (u i) 2 μ ≤ C)
    (ht : Tendsto (fun i => lpNorm (fun t => D.VEmbed (u i t) - D.VEmbed (v t)) 2 μ) l (𝓝 0))

include hC ht in
theorem path_four_tendsto_toLp :
    Tendsto (fun i => ((hu i).continuousLinearMap_comp (D.VEmbedFour hd)).toLp _) l
      (𝓝 ((hv.continuousLinearMap_comp (D.VEmbedFour hd)).toLp _)) :=
  (Energy.tendsto_toLp_iff (fun i => (hu i).continuousLinearMap_comp (D.VEmbedFour hd))
    (hv.continuousLinearMap_comp (D.VEmbedFour hd))).mpr (D.path_four_tendsto hd hu hv hC ht)

/-- The physical quadratic term as a genuine L¹ equivalence class. -/
def convectionPathLp {y : α → D.VGraph} (hy : MemLp y 2 μ) : Lp D.VDual 1 μ :=
  MemLp.toLp (E := D.VDual) (fun t => D.trilinear hd (y t) (y t))
    (D.trilinear_path_memLp hd hy hy)

include hC ht in
theorem trilinear_path_tendsto_toLp :
    Tendsto (fun i => D.convectionPathLp hd (hu i)) l (𝓝 (D.convectionPathLp hd hv)) :=
  Energy.dual_tendsto_toLp (X := D.VGraph)
    (fun i => D.trilinear_path_memLp hd (hu i) (hu i))
    (D.trilinear_path_memLp hd hv hv) (D.trilinear_path_tendsto hd hu hv hC ht)

include hu hv hC ht in
theorem trilinear_integral_tendsto [l.IsCountablyGenerated]
    {w : ι → α → D.VGraph} {z : α → D.VGraph} {R : ℝ}
    (hw : ∀ i, AEStronglyMeasurable (w i) μ) (hR : ∀ i, ∀ᵐ t ∂μ, ‖w i t‖ ≤ R)
    (hz : ∀ᵐ t ∂μ, Tendsto (fun i => w i t) l (𝓝 (z t))) :
    Tendsto (fun i => ∫ t, D.trilinear hd (u i t) (u i t) (w i t) ∂μ) l
      (𝓝 (∫ t, D.trilinear hd (v t) (v t) (z t) ∂μ)) :=
  Energy.pairing_tendsto (fun i => D.trilinear_path_memLp hd (hu i) (hu i))
    (D.trilinear_path_memLp hd hv hv) (D.trilinear_path_tendsto hd hu hv hC ht) hw hR hz

end NavierStokes.Domain
