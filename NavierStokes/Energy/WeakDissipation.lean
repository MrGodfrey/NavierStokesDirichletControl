module

public import NavierStokes.Energy.WeakPaths
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Identifying the velocity and lower semicontinuity of dissipation
-/

@[expose] public section

open Set Filter MeasureTheory
open scoped Topology RealInnerProductSpace

noncomputable section

namespace NavierStokes.Energy

variable {α X Y ι : Type*} [MeasurableSpace α]
  [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  {μ : Measure α} {l : Filter ι} {f : ι → α → X} {u : α → X}

theorem WeakL2.inner (h : WeakL2 μ l f u) (z : Lp X 2 μ) :
    Tendsto (fun i => ⟪z, (h.mem i).toLp _⟫) l (𝓝 ⟪z, h.limit.toLp _⟫) := by
  have he : (Lp.memLp z).toLp _ = z := Lp.ext (Lp.memLp z).coeFn_toLp
  rw [← he]
  simp only [inner_toLp_eq_integral]
  exact h.test z (Lp.memLp z)

theorem WeakL2.eq_of_strong [l.NeBot] (h : WeakL2 μ l f u) {v : α → X} (hv : MemLp v 2 μ)
    (ht : Tendsto (fun i => lpNorm (fun t => f i t - v t) 2 μ) l (𝓝 0)) :
    u =ᵐ[μ] v := by
  have he : Tendsto (fun i => (h.mem i).toLp _) l (𝓝 (hv.toLp _)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simp only [← MemLp.toLp_sub, Lp.norm_toLp]
    exact ht
  have heq : h.limit.toLp _ = hv.toLp _ := by
    apply ext_inner_left ℝ
    intro z
    exact tendsto_nhds_unique (h.inner z) ((tendsto_const_nhds (x := z)).inner he)
  exact h.limit.coeFn_toLp.symm.trans ((Lp.ext_iff.mp heq).trans hv.coeFn_toLp)

/-- Refine a subsequence already converging in the bulk. -/
theorem weakL2_subseq_identify [CompleteSpace X] [CompleteSpace Y] (A : X →L[ℝ] Y)
    (y : ℕ → α → X) (hy : ∀ n, MemLp (y n) 2 μ)
    {C : ℝ} (hC : ∀ n, lpNorm (y n) 2 μ ≤ C)
    {v : α → Y} (hv : MemLp v 2 μ)
    (ht : Tendsto (fun n => lpNorm (fun t => A (y n t) - v t) 2 μ) atTop (𝓝 0)) :
    ∃ (φ : ℕ → ℕ) (w : α → X), StrictMono φ ∧ WeakL2 μ atTop (y ∘ φ) w ∧
      (fun t => A (w t)) =ᵐ[μ] v := by
  obtain ⟨φ, w, hφ, h⟩ := weakL2_subseq y hy hC
  exact ⟨φ, w, hφ, h, (h.map A).eq_of_strong hv (ht.comp hφ.tendsto_atTop)⟩

/-- Affine minorants allow simultaneous pointwise and integral energy limits. -/
theorem weak_sq_minorant {y : ι → X} {x : X}
    (hy : ∀ z : X, Tendsto (fun i => ⟪z, y i⟫) l (𝓝 ⟪z, x⟫)) :
    ∃ a : ι → ℝ, Tendsto a l (𝓝 (‖x‖ ^ 2)) ∧ ∀ i, a i ≤ ‖y i‖ ^ 2 := by
  refine ⟨fun i => 2 * ⟪x, y i⟫ - ‖x‖ ^ 2, ?_, fun i => ?_⟩
  · have h := ((tendsto_const_nhds (x := (2 : ℝ))).mul (hy x)).sub
      (tendsto_const_nhds (x := ‖x‖ ^ 2))
    rw [real_inner_self_eq_norm_sq, two_mul, add_sub_cancel_right] at h
    exact h
  · linarith only [norm_sub_sq_real x (y i), sq_nonneg ‖x - y i‖]

theorem WeakL2.sq_minorant (h : WeakL2 μ l f u) :
    ∃ a : ι → ℝ, Tendsto a l (𝓝 (∫ t, ‖u t‖ ^ 2 ∂μ)) ∧
      ∀ i, a i ≤ ∫ t, ‖f i t‖ ^ 2 ∂μ := by
  obtain ⟨a, ha, hb⟩ := weak_sq_minorant h.inner
  simp only [norm_toLp_sq_eq_integral] at ha hb
  exact ⟨a, ha, hb⟩

theorem WeakL2.sq_liminf [l.NeBot] (h : WeakL2 μ l f u)
    {C : ℝ} (hC : ∀ i, lpNorm (f i) 2 μ ≤ C) :
    (∫ t, ‖u t‖ ^ 2 ∂μ) ≤ liminf (fun i => ∫ t, ‖f i t‖ ^ 2 ∂μ) l := by
  obtain ⟨a, ha, hb⟩ := h.sq_minorant
  have hbd (i : ι) : (∫ t, ‖f i t‖ ^ 2 ∂μ) ≤ C ^ 2 := by
    rw [← norm_toLp_sq_eq_integral (h.mem i), Lp.norm_toLp]
    exact pow_le_pow_left₀ lpNorm_nonneg (hC i) _
  rw [← ha.liminf_eq]
  exact liminf_le_liminf (Eventually.of_forall hb) ha.isBoundedUnder_ge
    (isBoundedUnder_of_eventually_le (Eventually.of_forall hbd)).isCoboundedUnder_ge

/-- Lower semicontinuity on every measurable time subregion, after
applying any bounded gradient or projection map. -/
theorem WeakL2.dissipation_liminf [CompleteSpace X] [CompleteSpace Y] [l.NeBot]
    (h : WeakL2 μ l f u) {C : ℝ} (hC : ∀ i, lpNorm (f i) 2 μ ≤ C)
    (A : X →L[ℝ] Y) {s : Set α} (hs : MeasurableSet s) :
    (∫ t in s, ‖A (u t)‖ ^ 2 ∂μ) ≤ liminf (fun i => ∫ t in s, ‖A (f i t)‖ ^ 2 ∂μ) l := by
  refine ((h.map A).restrict hs).sq_liminf (C := ‖A‖ * C) fun i => ?_
  have hnorm : lpNorm (f i) 2 (μ.restrict s) ≤ C :=
    (ENNReal.toReal_mono (h.mem i).eLpNorm_ne_top
      (eLpNorm_mono_measure (f i) Measure.restrict_le_self)).trans (hC i)
  refine (lpNorm_mono_real (((h.mem i).restrict s).norm.const_smul ‖A‖)
    (fun t => A.le_opNorm (f i t))).trans ?_
  rw [lpNorm_const_smul, lpNorm_norm ((h.mem i).restrict s).aestronglyMeasurable]
  change ‖‖A‖‖ * _ ≤ _
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  exact mul_le_mul_of_nonneg_left hnorm (norm_nonneg _)

end NavierStokes.Energy
