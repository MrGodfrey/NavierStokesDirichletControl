module

public import NavierStokes.Energy.DriftForce
public import NavierStokes.Energy.VariableCompactness
public import NavierStokes.Energy.NonlinearInterpolation

/-!
# Passing the velocity-dependent force to the limit

Continuity on the closed time interval suffices. The force is evaluated on
the limiting graph path, which need only be square-integrable.
-/

@[expose] public section

open Set MeasureTheory Filter Topology

namespace NavierStokes.Energy

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] {a b M : ℝ}
  {A : ℝ → X →L[ℝ] Y} {x : ℝ → X}

theorem apply_linear_mem_norm (hA : ContinuousOn A (Icc a b))
    (hM : ∀ t ∈ Icc a b, ‖A t‖ ≤ M) (hx : MemLp x 2 (volume.restrict (Icc a b))) :
    MemLp (fun t => A t (x t)) 2 (volume.restrict (Icc a b)) ∧
    lpNorm (fun t => A t (x t)) 2 (volume.restrict (Icc a b)) ≤
      ‖M‖ * lpNorm x 2 (volume.restrict (Icc a b)) := by
  have hc : Continuous (fun p : (X →L[ℝ] Y) × X => p.1 p.2) :=
    continuous_fst.clm_apply continuous_snd
  have hm := hc.comp_aestronglyMeasurable (f := fun t => (A t, x t))
    ((hA.aestronglyMeasurable measurableSet_Icc).prodMk hx.aestronglyMeasurable)
  have hg := hx.norm.const_smul M
  have he : ∀ᵐ t ∂volume.restrict (Icc a b), ‖A t (x t)‖ ≤ (M • fun t => ‖x t‖) t :=
    (ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall fun t ht =>
      ((A t).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hM t ht) (norm_nonneg _)))
  refine ⟨hg.mono' hm he, ?_⟩
  refine le_trans (b := lpNorm (M • fun t => ‖x t‖) 2 (volume.restrict (Icc a b))) ?_ ?_
  · rw [← toReal_eLpNorm, ← toReal_eLpNorm]
    exact ENNReal.toNNReal_mono hg.eLpNorm_ne_top (eLpNorm_mono_ae_real hm he)
  · rw [lpNorm_const_smul, lpNorm_norm hx.aestronglyMeasurable]
    exact le_rfl

theorem affine_linear_mem (hA : ContinuousOn A (Icc a b)) {g : ℝ → Y}
    (hg : MemLp g 2 (volume.restrict (Icc a b))) (hx : MemLp x 2 (volume.restrict (Icc a b))) :
    MemLp (fun t => g t + A t (x t)) 2 (volume.restrict (Icc a b)) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hA
  exact hg.add (apply_linear_mem_norm hA hM hx).1

theorem affine_linear_tendsto (hA : ContinuousOn A (Icc a b)) (g : ℝ → Y)
    {v : ℕ → ℝ → X} (hv : ∀ n, MemLp (v n) 2 (volume.restrict (Icc a b)))
    (hx : MemLp x 2 (volume.restrict (Icc a b)))
    (ht : Tendsto (fun n => lpNorm (fun t => v n t - x t) 2 (volume.restrict (Icc a b)))
      atTop (𝓝 0)) :
    Tendsto (fun n => lpNorm (fun t => (g t + A t (v n t)) - (g t + A t (x t))) 2
      (volume.restrict (Icc a b))) atTop (𝓝 0) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hA
  simp only [add_sub_add_left_eq_sub, ← map_sub]
  refine squeeze_zero (fun _ => lpNorm_nonneg)
    (fun n => (apply_linear_mem_norm hA hM ((hv n).sub hx)).2) ?_
  simpa only [mul_zero] using! (tendsto_const_nhds (x := ‖M‖)).mul ht

end NavierStokes.Energy

namespace NavierStokes.Domain

open Energy

variable {d : ℕ} (D : Domain d) (hd : d = 2 ∨ d = 3)
  {a b : ℝ} {B : ℝ → D.Drift} {g : ℝ → D.VDual}

theorem driftForce_mem (hB : ContinuousOn B (Icc a b))
    (hg : MemLp g 2 (volume.restrict (Icc a b))) {v : ℝ → D.VGraph}
    (hv : MemLp v 2 (volume.restrict (Icc a b))) :
    MemLp (D.driftForce hd B g v) 2 (volume.restrict (Icc a b)) :=
  affine_linear_mem (X := D.VelocityFour) (Y := D.VDual) hB hg
    (hv.continuousLinearMap_comp (D.VEmbedFour hd))

set_option maxHeartbeats 600000 in
theorem driftForce_tendsto (hB : ContinuousOn B (Icc a b)) (g : ℝ → D.VDual)
    {z : ℕ → ℝ → D.VGraph} {v : ℝ → D.VGraph}
    (hz : ∀ n, MemLp (z n) 2 (timeMeasure a b)) (hv : MemLp v 2 (timeMeasure a b))
    {C : ℝ} (hC : ∀ n, lpNorm (z n) 2 (timeMeasure a b) ≤ C)
    (ht : Tendsto (fun n => lpNorm (fun t => D.VEmbed (z n t) - D.VEmbed (v t)) 2
      (timeMeasure a b)) atTop (𝓝 0)) :
    Tendsto (fun n => lpNorm (fun t => D.driftForce hd B g (z n) t - D.driftForce hd B g v t)
      2 (timeMeasure a b)) atTop (𝓝 0) := by
  have hμ : timeMeasure a b = volume.restrict (Icc a b) :=
    Measure.restrict_congr_set Ioo_ae_eq_Icc
  have h4 := D.path_four_tendsto hd hz hv hC ht
  rw [hμ] at hz hv h4 ⊢
  exact affine_linear_tendsto (X := D.VelocityFour) (Y := D.VDual) hB g
    (fun n => (hz n).continuousLinearMap_comp (D.VEmbedFour hd))
    (hv.continuousLinearMap_comp (D.VEmbedFour hd)) h4

variable {D hd} {ν C : ℝ} {y : D.Velocity} {w : ∀ n, ℝ → D.trial n}
  {φ : ℕ → ℕ} {u : ℝ → D.Velocity} {v : ℝ → D.VGraph}

/-- The actual Galerkin loads converge strongly to the prescribed affine
function of the graph limit, on the existing compact subsequence. -/
theorem VariableLimit.driftForce_tendsto
    (h : D.VariableLimit hd ν C
      (fun n => D.driftForce hd B g (fun t => D.trialLift n (w n t))) a b y w φ u v)
    (hB : ContinuousOn B (Icc a b)) :
    Tendsto (fun n => lpNorm (fun t =>
      D.driftForce hd B g (fun s => D.trialLift (φ n) (w (φ n) s)) t - D.driftForce hd B g v t)
      2 (timeMeasure a b)) atTop (𝓝 0) := by
  refine D.driftForce_tendsto hd hB g h.graph.mem h.graph.limit (fun n => h.uniform (φ n)) ?_
  refine h.strong.congr' (Eventually.of_forall fun n => ?_)
  apply congrArg ENNReal.toReal
  apply eLpNorm_congr_ae
  filter_upwards [h.identify] with t ht
  rw [ht]

end NavierStokes.Domain
