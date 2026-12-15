module

public import NavierStokes.Energy.PhysicalEstimate

/-!
# A uniformly bounded sequence of physical Galerkin solutions

Use the open-interval time measure of the PDE definitions. Both estimates
are explicit functions of the data and domain, independent of the stage.
-/

@[expose] public section

open Set MeasureTheory Filter Topology
open scoped ENNReal

noncomputable section

namespace NavierStokes.Domain

variable {d : ℕ} (D : Domain d) {a b ν : ℝ} {f : ℝ → D.VDual} {y : D.Velocity}
  {hd : d = 2 ∨ d = 3} {n : ℕ} {u : ℝ → D.trial n}

theorem free_velocity_bound (h : D.SolvesFree hd ν f a b y n u) (hν : 0 < ν)
    (hf : MemLp f 2 (volume.restrict (Icc a b))) :
    ∀ t ∈ Icc a b, ‖D.VEmbed (D.trialLift n (u t))‖ ≤ Real.sqrt (D.freeBudget ν a b f y) := by
  intro t ht
  rw [D.trialLift_image]
  exact Real.le_sqrt_of_sq_le (D.free_mass_bound h hν hf ht)

theorem free_velocity_Linfty (h : D.SolvesFree hd ν f a b y n u) (hν : 0 < ν)
    (hf : MemLp f 2 (volume.restrict (Icc a b))) :
    MemLp (fun t => D.VEmbed (D.trialLift n (u t))) ∞ (timeMeasure a b) := by
  have hc := D.VEmbed.continuous.comp_continuousOn (D.free_lift_continuous h)
  refine memLp_top_of_bound ((hc.mono Ioo_subset_Icc_self).aestronglyMeasurable
    measurableSet_Ioo) (Real.sqrt (D.freeBudget ν a b f y)) ?_
  exact (ae_restrict_iff' measurableSet_Ioo).mpr
    (Eventually.of_forall fun t ht => D.free_velocity_bound h hν hf t (Ioo_subset_Icc_self ht))

/-- The projections of a datum from the mass closure of the graph converge
strongly at the initial time. The estimates hold up to both endpoints. -/
theorem free_approximation (hd : d = 2 ∨ d = 3) (hab : a ≤ b) (hν : 0 < ν)
    (hf : MemLp f 2 (timeMeasure a b)) (hy : y ∈ closure D.V) :
    ∃ (w : ∀ n, ℝ → D.trial n) (v : ℕ → ℝ → D.VGraph),
      (∀ n, D.SolvesFree hd ν f a b y n (w n)) ∧
      (∀ n t, v n t = D.trialLift n (w n t)) ∧
      Tendsto (fun n => D.VEmbed (v n a)) atTop (𝓝 y) ∧
      (∀ n, MemLp (fun t => D.VEmbed (v n t)) ∞ (timeMeasure a b)) ∧
      (∀ n, ∀ t ∈ Icc a b, ‖D.VEmbed (v n t)‖ ≤ Real.sqrt (D.freeBudget ν a b f y)) ∧
      (∀ n, MemLp (v n) 2 (timeMeasure a b)) ∧
      ∀ n, lpNorm (v n) 2 (timeMeasure a b) ≤
        Real.sqrt (D.freeBudget ν a b f y / (ν / D.graphFactor)) := by
  have hμ : timeMeasure a b = volume.restrict (Icc a b) :=
    Measure.restrict_congr_set Ioo_ae_eq_Icc
  rw [hμ] at hf
  choose w hw using fun n => D.solveFree hd hab ν hf n y
  refine ⟨w, fun n t => D.trialLift n (w n t), hw, fun _ _ => rfl, ?_,
    fun n => D.free_velocity_Linfty (hw n) hν hf,
    fun n => D.free_velocity_bound (hw n) hν hf, ?_, ?_⟩
  · have he (n : ℕ) : D.VEmbed (D.trialLift n (w n a)) = (D.trialDatum n y : D.Velocity) := by
      rw [(hw n).initial, D.trialLift_image]
    simp only [he]
    exact D.trialDatum_tendsto hy
  · rw [hμ]
    exact fun n => D.free_lift_L2 (hw n)
  · rw [hμ]
    exact fun n => Real.le_sqrt_of_sq_le (D.free_graph_bound (hw n) hab hν hf)

end NavierStokes.Domain
