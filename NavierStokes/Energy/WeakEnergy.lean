module

public import NavierStokes.Energy.WeakDissipation
public import NavierStokes.Spaces.Domain
import Mathlib.Tactic.Positivity

/-!
# Energy inequalities under weak convergence

At the initial endpoint only an upper bound on kinetic energy is needed.
At the final endpoint and for the derivative term the lower bounds are
obtained simultaneously from the two affine minorants.
-/

@[expose] public section

open Set Filter MeasureTheory
open scoped Topology RealInnerProductSpace

noncomputable section

namespace NavierStokes.Energy

variable {α X H G ι : Type*} [MeasurableSpace α]
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
  {μ : Measure α} {l : Filter ι}

theorem WeakL2.energy_limit [l.NeBot] {f : ι → α → X} {u : α → X}
    (h : WeakL2 μ l f u) (A : X →L[ℝ] G)
    {ν : ℝ} (hν : 0 ≤ ν)
    {y : ι → H} {x : H} (hy : ∀ z : H, Tendsto (fun i => ⟪z, y i⟫) l (𝓝 ⟪z, x⟫))
    {r : ι → ℝ} {R : ℝ} (hr : Tendsto r l (𝓝 R))
    (hb : ∀ᶠ i in l, ‖y i‖ ^ 2 + 2 * ν * (∫ t, ‖A (f i t)‖ ^ 2 ∂μ) ≤ r i) :
    ‖x‖ ^ 2 + 2 * ν * (∫ t, ‖A (u t)‖ ^ 2 ∂μ) ≤ R := by
  obtain ⟨m, hm, hm'⟩ := weak_sq_minorant hy
  obtain ⟨a, ha, ha'⟩ := (h.map A).sq_minorant
  refine le_of_tendsto_of_tendsto (hm.add ((tendsto_const_nhds (x := 2 * ν)).mul ha)) hr ?_
  filter_upwards [hb] with i hi
  exact (add_le_add (hm' i) (mul_le_mul_of_nonneg_left (ha' i) (by positivity))).trans hi

theorem WeakL2.energy_dual [l.NeBot] {f : ι → α → X} {u : α → X}
    (h : WeakL2 μ l f u) (A : X →L[ℝ] G)
    {ν : ℝ} (hν : 0 ≤ ν) {F : α → StrongDual ℝ X} (hF : MemLp F 2 μ)
    {y₀ y : ι → H} {x₀ x : H} (hy₀ : Tendsto y₀ l (𝓝 x₀))
    (hy : ∀ z : H, Tendsto (fun i => ⟪z, y i⟫) l (𝓝 ⟪z, x⟫))
    (hb : ∀ᶠ i in l, ‖y i‖ ^ 2 + 2 * ν * (∫ t, ‖A (f i t)‖ ^ 2 ∂μ) ≤
        ‖y₀ i‖ ^ 2 + 2 * (∫ t, F t (f i t) ∂μ)) :
    ‖x‖ ^ 2 + 2 * ν * (∫ t, ‖A (u t)‖ ^ 2 ∂μ) ≤
      ‖x₀‖ ^ 2 + 2 * (∫ t, F t (u t) ∂μ) :=
  h.energy_limit A hν hy ((hy₀.norm.pow 2).add ((tendsto_const_nhds (x := (2 : ℝ))).mul
    (h.dual hF))) hb

variable {a b s t : ℝ}

theorem timeMeasure_restrict_Ioc (ha : a ≤ s) (hb : t ≤ b) :
    (timeMeasure a b).restrict (Ioc s t) = volume.restrict (Ioc s t) := by
  have he : timeMeasure a b = volume.restrict (Icc a b) :=
    Measure.restrict_congr_set Ioo_ae_eq_Icc
  rw [he, Measure.restrict_restrict measurableSet_Ioc,
    inter_eq_left.mpr (show Ioc s t ⊆ Icc a b from fun _ hx =>
      ⟨ha.trans hx.1.le, hx.2.trans hb⟩)]

theorem timeMeasure_Ioc_le (ha : a ≤ s) (hb : t ≤ b) :
    volume.restrict (Ioc s t) ≤ timeMeasure a b :=
  (timeMeasure_restrict_Ioc ha hb).symm.le.trans Measure.restrict_le_self

omit [CompleteSpace X] in
theorem WeakL2.interval {f : ι → ℝ → X} {u : ℝ → X}
    (h : WeakL2 (timeMeasure a b) l f u) (ha : a ≤ s) (hb : t ≤ b) :
    WeakL2 (volume.restrict (Ioc s t)) l f u := by
  rw [← timeMeasure_restrict_Ioc ha hb]
  exact h.restrict measurableSet_Ioc

end NavierStokes.Energy
