module

public import NavierStokes.Energy.NonlinearInterpolation
public import NavierStokes.Spaces.ConvectionDual
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Strong convergence of physical convection in the dual test space

The divergence form of convection moves the derivative onto the test
velocity. The two factors then use the strong L²(time; L⁴) convergence
and boundedness established by mixed-norm interpolation.
-/

@[expose] public section

open MeasureTheory Filter
open scoped Topology ENNReal

noncomputable section

namespace NavierStokes.Domain

variable {d : ℕ} (D : Domain d) {α : Type*} [MeasurableSpace α] {μ : Measure α}

theorem fluxDual_continuous :
    Continuous (fun z : D.VelocityFour × D.VelocityFour => D.fluxDual z.1 z.2) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  exact D.fluxDual_tendsto (continuous_fst.tendsto z) (continuous_snd.tendsto z)

private theorem path_pair_measurable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X → X → Y) (hf : Continuous (fun z : X × X => f z.1 z.2))
    {a b : α → X} (ha : AEStronglyMeasurable a μ) (hb : AEStronglyMeasurable b μ) :
    AEStronglyMeasurable (fun t => f (a t) (b t)) μ :=
  hf.comp_aestronglyMeasurable (f := fun t => (a t, b t)) (ha.prodMk hb)

theorem fluxDual_path_le {a b : α → D.VelocityFour} (ha : MemLp a 2 μ) (hb : MemLp b 2 μ) :
    MemLp (fun t => D.fluxDual (a t) (b t)) 1 μ ∧
    lpNorm (fun t => D.fluxDual (a t) (b t)) 1 μ ≤ (d : ℝ) * lpNorm a 2 μ * lpNorm b 2 μ := by
  have hm : AEStronglyMeasurable (fun t => D.fluxDual (a t) (b t)) μ :=
    path_pair_measurable D.fluxDual D.fluxDual_continuous
      ha.aestronglyMeasurable hb.aestronglyMeasurable
  have h := Energy.lpNorm_of_pointwise_product (G := D.VDual)
    (w := fun t => D.fluxDual (a t) (b t)) ha hb hm (a := 1) (b := 1)
    zero_lt_one zero_lt_one (Nat.cast_nonneg d) (p := 2) (q := 2) (r := 1)
    zero_lt_one (by norm_num) (by norm_num) (by
      filter_upwards with t
      simpa only [Real.rpow_one] using D.fluxDual_le (a t) (b t))
  simpa only [Real.rpow_one] using h

theorem fluxDual_path_diff_le {a b : α → D.VelocityFour} (ha : MemLp a 2 μ) (hb : MemLp b 2 μ) :
    lpNorm (fun t => D.fluxDual (a t) (a t) - D.fluxDual (b t) (b t)) 1 μ ≤
      (d : ℝ) * (lpNorm a 2 μ + lpNorm b 2 μ) * lpNorm (a - b) 2 μ := by
  have hm : AEStronglyMeasurable
      (fun t => D.fluxDual (a t) (a t) - D.fluxDual (b t) (b t)) μ :=
    (D.fluxDual_path_le ha ha).1.aestronglyMeasurable.sub
      (D.fluxDual_path_le hb hb).1.aestronglyMeasurable
  have h := (Energy.lpNorm_of_pointwise_product (G := D.VDual)
    (w := fun t => D.fluxDual (a t) (a t) - D.fluxDual (b t) (b t)) (ha.norm.add hb.norm) (ha.sub hb) hm
    (a := 1) (b := 1) zero_lt_one zero_lt_one (Nat.cast_nonneg d) (p := 2) (q := 2) (r := 1)
    zero_lt_one (by norm_num) (by norm_num) (by
      filter_upwards with t
      simp only [Real.rpow_one, Pi.add_apply, Pi.sub_apply, Real.norm_of_nonneg
        (add_nonneg (norm_nonneg _) (norm_nonneg _))]
      exact D.fluxDual_diff_le (a t) (b t))).2
  simp only [Real.rpow_one] at h
  refine h.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)) lpNorm_nonneg)
  simpa only [lpNorm_norm ha.aestronglyMeasurable, lpNorm_norm hb.aestronglyMeasurable]
    using lpNorm_add_le (g := fun t => ‖b t‖) ha.norm (by norm_num)

/-- Test-dual convergence of the quadratic flux under strong convergence
in the two-factor path space. -/
theorem fluxDual_path_tendsto {ι : Type*} {l : Filter ι}
    {a : ι → α → D.VelocityFour} {b : α → D.VelocityFour}
    (ha : ∀ i, MemLp (a i) 2 μ) (hb : MemLp b 2 μ)
    {C : ℝ} (hC : ∀ i, lpNorm (a i) 2 μ ≤ C)
    (ht : Tendsto (fun i => lpNorm (a i - b) 2 μ) l (𝓝 0)) :
    Tendsto (fun i => lpNorm
      (fun t => D.fluxDual (a i t) (a i t) - D.fluxDual (b t) (b t)) 1 μ) l (𝓝 0) := by
  have bound (i : ι) := (D.fluxDual_path_diff_le (ha i) hb).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (add_le_add_left (hC i) (lpNorm b 2 μ)) (Nat.cast_nonneg _)) lpNorm_nonneg)
  refine squeeze_zero (fun _ => lpNorm_nonneg) bound ?_
  simpa only [mul_zero] using
    (tendsto_const_nhds (x := (d : ℝ) * (C + lpNorm b 2 μ))).mul ht

variable (hd : d = 2 ∨ d = 3)

theorem trilinear_path_memLp {u v : α → D.VGraph}
    (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) :
    MemLp (fun t => D.trilinear hd (u t) (v t)) 1 μ := by
  simp only [D.trilinear_eq_fluxDual]
  exact (D.fluxDual_path_le (hu.continuousLinearMap_comp (D.VEmbedFour hd))
    (hv.continuousLinearMap_comp (D.VEmbedFour hd))).1

/-- The Galerkin nonlinear limit in L¹(time; V'). -/
theorem trilinear_path_tendsto {ι : Type*} {l : Filter ι}
    {u : ι → α → D.VGraph} {v : α → D.VGraph}
    (hu : ∀ i, MemLp (u i) 2 μ) (hv : MemLp v 2 μ)
    {C : ℝ} (hC : ∀ i, lpNorm (u i) 2 μ ≤ C)
    (ht : Tendsto (fun i => lpNorm (fun t => D.VEmbed (u i t) - D.VEmbed (v t)) 2 μ) l (𝓝 0)) :
    Tendsto (fun i => lpNorm
      (fun t => D.trilinear hd (u i t) (u i t) - D.trilinear hd (v t) (v t)) 1 μ)
        l (𝓝 0) := by
  simp only [D.trilinear_eq_fluxDual]
  exact D.fluxDual_path_tendsto
    (fun i => (hu i).continuousLinearMap_comp (D.VEmbedFour hd))
    (hv.continuousLinearMap_comp (D.VEmbedFour hd))
    (C := D.sobolevFourConst * C)
    (fun i => (D.path_four_le hd (hu i)).trans
      (mul_le_mul_of_nonneg_left (hC i) D.sobolevFourConst_nonneg))
    (D.path_four_tendsto hd hu hv hC ht)

end NavierStokes.Domain
