module

public import NavierStokes.Linear.SmoothingGradient
public import NavierStokes.Linear.SmoothingStep
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Replacing a quadratic stress by an L²-close oscillating field -/


@[expose] public section

open Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology NNReal
noncomputable section
namespace NavierStokes.Linear

open Domain Strong Stokes

open scoped ContDiff
namespace Smoothing


variable {n : ℕ} {D : Domain n} {A : ℝ} {v : D.VGraph}

section Product
variable {X E : Type} [MeasurableSpace X] [NormedAddCommGroup E]
    {μ : Measure X}

theorem norm_product (u w : Lp E 2 μ) :
    Integrable (fun x => ‖u x‖ * ‖w x‖) μ ∧ (∫ x, ‖u x‖ * ‖w x‖ ∂μ) ≤ ‖u‖ * ‖w‖ := by
  have hu := (Lp.memLp u).norm
  have hw := (Lp.memLp w).norm
  have he : (fun x => ⟪hu.toLp _ x,hw.toLp _ x⟫) =ᵐ[μ] fun x => ‖u x‖ * ‖w x‖ := by
    filter_upwards [hu.coeFn_toLp,hw.coeFn_toLp] with x hx hy
    rw [hx,hy,Real.inner_apply,mul_comm]
  refine ⟨(L2.integrable_inner (𝕜 := ℝ) _ _).congr he,?_⟩
  rw [← integral_congr_ae he,← L2.inner_def]
  refine (real_inner_le_norm _ _).trans_eq ?_
  rw [Lp.norm_toLp,Lp.norm_toLp,eLpNorm_norm _ (Lp.aestronglyMeasurable u),
    eLpNorm_norm _ (Lp.aestronglyMeasurable w)]
  rfl

end Product

def stressRow (i : Fin n) (v : D.VGraph) (u w : D.Velocity) (x : Point n) :=
  u x i * ⟪v.val.snd i x,w x⟫

def stress (v : D.VGraph) (u w : D.Velocity) :=
  ∑ i, ∫ x, stressRow i v u w x ∂D.bulk

theorem stress_row (hA : 0 ≤ A) (i : Fin n) (hv : ∀ᵐ x ∂D.bulk, ‖v.val.snd i x‖ ≤ A)
    (u w : D.Velocity) : Integrable (stressRow i v u w) D.bulk ∧
      |∫ x, stressRow i v u w x ∂D.bulk| ≤ A * (‖u‖ * ‖w‖) := by
  obtain ⟨hi,he⟩ := norm_product u w
  have hb : ∀ᵐ x ∂D.bulk, ‖stressRow i v u w x‖ ≤ A * (‖u x‖ * ‖w x‖) := by
    filter_upwards [hv] with x hx
    rw [stressRow,norm_mul]
    refine (mul_le_mul (PiLp.norm_apply_le _ _) ((norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right hx (norm_nonneg _))) (norm_nonneg _) (norm_nonneg _)).trans_eq ?_
    ring
  have ha := ((EuclideanSpace.proj i : Point n →L[ℝ] ℝ).continuous.comp_aestronglyMeasurable
    (Lp.aestronglyMeasurable u)).mul
    ((Lp.aestronglyMeasurable (v.val.snd i)).inner (𝕜 := ℝ) (Lp.aestronglyMeasurable w))
  refine ⟨(hi.const_mul A).mono' ha hb,?_⟩
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (hi.const_mul A) hb).trans ?_
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left he hA

theorem stress_bound (hA : 0 ≤ A) (hv : ∀ i, ∀ᵐ x ∂D.bulk, ‖v.val.snd i x‖ ≤ A)
    (u w : D.Velocity) : |stress v u w| ≤ n * (A * (‖u‖ * ‖w‖)) := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum
    (fun i _ => (stress_row hA i (hv i) u w).2)).trans_eq ?_)
  simp

theorem stress_change (hA : 0 ≤ A) (hv : ∀ i, ∀ᵐ x ∂D.bulk, ‖v.val.snd i x‖ ≤ A)
    (u w : D.Velocity) :
    stress v u u - stress v w w = stress v (u-w) u + stress v w (u-w) := by
  simp only [stress,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have hi := fun f g => (stress_row hA i (hv i) f g).1
  rw [← integral_sub (hi _ _) (hi _ _),← integral_add (hi _ _) (hi _ _)]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub u w] with x hx
  simp only [stressRow,hx,Pi.sub_apply,PiLp.sub_apply,inner_sub_right]
  ring

theorem stress_gap (hA : 0 ≤ A) (hv : ∀ i, ∀ᵐ x ∂D.bulk, ‖v.val.snd i x‖ ≤ A)
    (u w : D.Velocity) :
    |stress v u u - stress v w w| ≤ n * A * (‖u‖ + ‖w‖) * ‖u-w‖ := by
  rw [stress_change hA hv]
  refine (abs_add_le _ _).trans ((add_le_add (stress_bound hA hv _ _) (stress_bound hA hv _ _)).trans_eq ?_)
  ring

theorem stress_trilinear (hd : n = 2 ∨ n = 3) (w v : D.VGraph) :
    D.trilinear hd w w v = -stress v (D.massInclusion w) (D.massInclusion w) := by
  rw [D.trilinear_skew hd, D.trilinear_apply]
  rfl

theorem stress_approx (hd : n = 2 ∨ n = 3)
    (hA : 0 ≤ A) (hv : ∀ i, ∀ᵐ x ∂D.bulk, ‖v.val.snd i x‖ ≤ A)
    {w : D.VGraph} {u : D.Velocity} {B E : ℝ}
    (hu : ‖u‖ ≤ B) (he : ‖D.massInclusion w-u‖ ≤ E) :
    -D.trilinear hd w w v ≤ stress v u u + n * A * (2*B+E) * E := by
  rw [stress_trilinear hd,neg_neg,add_comm,← sub_le_iff_le_add]
  have hn := (norm_nonneg _).trans he
  have hb := norm_le_norm_sub_add (D.massInclusion w) u
  refine ((le_abs_self _).trans (stress_gap hA hv (D.massInclusion w) u)).trans ?_
  exact mul_le_mul (mul_le_mul_of_nonneg_left (by linarith only [hu,hb,he])
    (by positivity)) he (norm_nonneg _) (by have := (norm_nonneg _).trans hu; positivity)

end Smoothing
end NavierStokes.Linear
