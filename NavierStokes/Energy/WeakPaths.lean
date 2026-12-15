module

public import NavierStokes.Energy.WeakSubsequence
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-!
# Weak convergence of square-integrable Hilbert-valued paths

All pairing statements use representatives, in particular after
restriction to subintervals. Limits are unique up to null sets.
-/

@[expose] public section

open Set Filter MeasureTheory InnerProductSpace
open scoped Topology RealInnerProductSpace

noncomputable section

namespace NavierStokes.Energy

variable {α X Y ι : Type*} [MeasurableSpace α]
  [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

structure WeakL2 (μ : Measure α) (l : Filter ι) (f : ι → α → X) (u : α → X) : Prop where
  mem : ∀ i, MemLp (f i) 2 μ
  limit : MemLp u 2 μ
  test : ∀ g : α → X, MemLp g 2 μ →
    Tendsto (fun i => ∫ t, ⟪g t, f i t⟫ ∂μ) l (𝓝 (∫ t, ⟪g t, u t⟫ ∂μ))

variable {μ : Measure α} {l : Filter ι} {f : ι → α → X} {u : α → X}

theorem inner_toLp_eq_integral {v : α → X} (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) :
    ⟪hu.toLp _, hv.toLp _⟫ = ∫ t, ⟪u t, v t⟫ ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hu.coeFn_toLp, hv.coeFn_toLp] with t ht ht'
  rw [ht, ht']

theorem norm_toLp_sq_eq_integral (hu : MemLp u 2 μ) :
    ‖hu.toLp _‖ ^ 2 = ∫ t, ‖u t‖ ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, inner_toLp_eq_integral hu hu]
  simp only [real_inner_self_eq_norm_sq]

theorem weakL2_subseq [CompleteSpace X] (y : ℕ → α → X)
    (hy : ∀ n, MemLp (y n) 2 μ) {C : ℝ} (hC : ∀ n, lpNorm (y n) 2 μ ≤ C) :
    ∃ (φ : ℕ → ℕ) (v : α → X), StrictMono φ ∧ WeakL2 μ atTop (y ∘ φ) v := by
  have h (n : ℕ) : ‖(hy n).toLp _‖ ≤ C := by
    rw [Lp.norm_toLp]
    exact hC n
  obtain ⟨φ, v, hφ, hv⟩ := hilbert_weak_subseq (fun n => (hy n).toLp _) h
  refine ⟨φ, v, hφ, fun n => hy (φ n), Lp.memLp v, fun g hg => ?_⟩
  have he : (Lp.memLp v).toLp _ = v := Lp.ext (Lp.memLp v).coeFn_toLp
  have ht := hv (hg.toLp _)
  rw [← he] at ht
  simpa only [inner_toLp_eq_integral, Function.comp_apply] using ht

theorem WeakL2.comp (h : WeakL2 μ l f u) {κ : Type*} {k : Filter κ}
    {φ : κ → ι} (hφ : Tendsto φ k l) :
    WeakL2 μ k (f ∘ φ) u :=
  ⟨fun i => h.mem (φ i), h.limit, fun g hg => (h.test g hg).comp hφ⟩

theorem WeakL2.restrict (h : WeakL2 μ l f u) {s : Set α} (hs : MeasurableSet s) :
    WeakL2 (μ.restrict s) l f u := by
  refine ⟨fun n => (h.mem n).restrict _, h.limit.restrict _, fun g hg => ?_⟩
  have he (v : α → X) : (∫ t, ⟪s.indicator g t, v t⟫ ∂μ) = ∫ t in s, ⟪g t, v t⟫ ∂μ := by
    rw [← integral_indicator hs]
    apply integral_congr_ae
    filter_upwards with t
    by_cases ht : t ∈ s <;> simp [ht]
  simpa only [he] using h.test (s.indicator g)
    ((memLp_indicator_iff_restrict hs.nullMeasurableSet).mpr hg)

theorem WeakL2.map [CompleteSpace X] [CompleteSpace Y] (h : WeakL2 μ l f u) (A : X →L[ℝ] Y) :
    WeakL2 μ l (fun i t => A (f i t)) (fun t => A (u t)) := by
  refine ⟨fun i => (h.mem i).continuousLinearMap_comp A, h.limit.continuousLinearMap_comp A,
    fun g hg => ?_⟩
  simpa only [ContinuousLinearMap.adjoint_inner_left] using
    h.test _ (hg.continuousLinearMap_comp A.adjoint)

theorem WeakL2.dual [CompleteSpace X] (h : WeakL2 μ l f u)
    {g : α → StrongDual ℝ X} (hg : MemLp g 2 μ) :
    Tendsto (fun i => ∫ t, g t (f i t) ∂μ) l (𝓝 (∫ t, g t (u t) ∂μ)) := by
  let A : StrongDual ℝ X →L[ℝ] X :=
    (toDual ℝ X).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have he (t : α) (x : X) : ⟪A (g t), x⟫ = g t x :=
    congrArg (fun L : StrongDual ℝ X => L x) ((toDual ℝ X).apply_symm_apply (g t))
  simpa only [he] using h.test _ (hg.continuousLinearMap_comp A)

end NavierStokes.Energy
