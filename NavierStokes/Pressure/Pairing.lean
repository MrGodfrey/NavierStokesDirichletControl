module

public import NavierStokes.Pressure.Residual
public import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.Tactic.Positivity

/-!
# Pairing a weakly continuous path with moving tests

The time interval of weak continuity need not agree with the test
cylinder. This allows a test crossing a join to be paired with either
piece up to the endpoint of the corresponding interval.
-/

@[expose] public section

namespace NavierStokes.Pressure

noncomputable section

open MeasureTheory Set Filter
open scoped RealInnerProductSpace Topology BoundedContinuousFunction

variable {d : ℕ} {D : Domain d} {a b s e : ℝ} {u : D.Path}

theorem weak_dual_bound (h : D.WeakOn u a b) :
    ∃ C : ℝ, ∀ t ∈ Icc a b, ‖innerSL ℝ (u t)‖ ≤ C := by
  let L := fun t : Icc a b => innerSL ℝ (u t)
  have hb (v : D.Velocity) : ∃ C, ∀ t, ‖L t v‖ ≤ C := by
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (h v)
    exact ⟨C, fun t => hC t t.2⟩
  obtain ⟨C,hC⟩ := banach_steinhaus hb
  exact ⟨C, fun t ht => hC ⟨t,ht⟩⟩

theorem weak_moving (h : D.WeakOn u a b) {v : D.Path} (hv : Continuous v) :
    ContinuousOn (fun t => ⟪u t, v t⟫) (Icc a b) := by
  obtain ⟨C, hC⟩ := weak_dual_bound h
  intro t ht
  have hn : Tendsto (fun r => C * ‖v r - v t‖) (𝓝[Icc a b] t) (𝓝 0) := by
    have hcn : Continuous (fun r => C * ‖v r - v t‖) :=
      continuous_const.mul (hv.sub continuous_const).norm
    simpa using (hcn.tendsto t).mono_left (nhdsWithin_le_nhds (s := Icc a b))
  have he : Tendsto (fun r => ⟪u r, v r⟫ - ⟪u r, v t⟫) (𝓝[Icc a b] t) (𝓝 0) := by
    apply squeeze_zero_norm' _ hn
    filter_upwards [self_mem_nhdsWithin] with r hr
    rw [← inner_sub_right]
    exact ((innerSL ℝ (u r)).le_opNorm (v r - v t)).trans
      (mul_le_mul_of_nonneg_right (hC r hr) (norm_nonneg _))
  simpa only [sub_add_cancel, zero_add] using! he.add (h (v t) t ht)

variable (D) (i : Fin d) (B : SpaceTime d →ᵇ ℝ)

theorem moving_mem (t : ℝ) :
    MemLp (fun x => B (t,x) • axis i) 2 D.bulk :=
  MemLp.of_bound ((B.continuous.comp (continuous_const.prodMk continuous_id)).smul
    continuous_const).aestronglyMeasurable (‖B‖ * ‖axis i‖) (ae_of_all _ fun x => by
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_right (B.norm_coe_le_norm _) (norm_nonneg _))

def moving (t : ℝ) : D.Velocity := (moving_mem D i B t).toLp _

theorem moving_ae (t : ℝ) : ⇑(moving D i B t) =ᵐ[D.bulk] fun x => B (t,x) • axis i :=
  (moving_mem D i B t).coeFn_toLp

theorem moving_inner (t : ℝ) (w : D.Velocity) :
    ⟪w, moving D i B t⟫ = ∫ x, w x i * B (t,x) ∂D.bulk := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [moving_ae D i B t] with x hx
  rw [hx, real_inner_smul_right]
  simp [axis, EuclideanSpace.inner_single_right, mul_comm]

theorem moving_sq (t r : ℝ) :
    ‖moving D i B r - moving D i B t‖ ^ 2 =
      ∫ x, ‖B (r,x) • axis i - B (t,x) • axis i‖ ^ 2 ∂D.bulk := by
  rw [Domain.l2_norm_sq]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (moving D i B r) (moving D i B t), moving_ae D i B r,
    moving_ae D i B t] with x hx hr ht
  rw [hx, Pi.sub_apply, hr, ht]

theorem moving_continuous : Continuous (moving D i B) := by
  rw [continuous_iff_continuousAt]
  intro t
  have h (r : ℝ) : Continuous (fun x => ‖B (r,x) • axis i - B (t,x) • axis i‖ ^ 2) := by
    fun_prop
  have hc : Continuous (fun r => ‖moving D i B r - moving D i B t‖ ^ 2) := by
    simp_rw [moving_sq]
    apply continuous_of_dominated (fun r => (h r).aestronglyMeasurable) _
      (integrable_const ((‖B‖ * ‖axis i‖ + ‖B‖ * ‖axis i‖) ^ 2))
    · exact ae_of_all _ fun _ => by fun_prop
    · intro r
      apply ae_of_all
      intro x
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      apply pow_le_pow_left₀ (norm_nonneg _)
      refine (norm_sub_le _ _).trans (add_le_add ?_ ?_) <;>
        rw [norm_smul] <;>
        exact mul_le_mul_of_nonneg_right (B.norm_coe_le_norm _) (norm_nonneg _)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa only [Real.sqrt_sq (norm_nonneg _), sub_self, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0),
    Real.sqrt_zero, Function.comp_def] using!
    (Real.continuous_sqrt.comp hc).tendsto t

variable {D}

def testPair (u : D.Path) (X : Fin d → D.Test s e) (t : ℝ) :=
  ∑ i, ∫ x, u t x i * X i (t,x) ∂D.bulk

theorem testPair_continuous (h : D.WeakOn u a b) (X : Fin d → D.Test s e) :
    ContinuousOn (testPair u X) (Icc a b) := by
  apply continuousOn_finsetSum
  intro i _
  exact (weak_moving h (moving_continuous D i (coefficient (X i)))).congr
    (fun t _ => (moving_inner D i (coefficient (X i)) t (u t)).symm)

theorem testPair_integrable (h : D.WeakOn u a b) (X : Fin d → D.Test s e) :
    Integrable (testPair u X) (timeMeasure a b) :=
  (testPair_continuous h X).integrableOn_Icc.mono_set Ioo_subset_Icc_self

theorem testPair_integrable_of_memLp (h : MemLp u 2 (timeMeasure a b))
    (X : Fin d → D.Test s e) : Integrable (testPair u X) (timeMeasure a b) :=
  integrable_finsetSum _ fun i _ => velocity_time i (coefficient (X i)) h

end
end NavierStokes.Pressure
