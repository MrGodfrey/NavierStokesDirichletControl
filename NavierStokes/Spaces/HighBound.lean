module

public import NavierStokes.Spaces.HighGrid
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# An interior L² bound for values up to the wall

The bound is a continuous seminorm on towers. At the root it involves
only derivatives of orders zero to d, including the cutoff factors.
-/

@[expose] public section

open Set Filter MeasureTheory Function
open scoped ContDiff ENNReal Topology

noncomputable section

namespace NavierStokes.Domain

variable {d : ℕ} {D : Domain d} {U : Set (Point d)}
  {F : List (Fin d) → Point d → ℝ} {g : List (Fin d) → D.Bulk ℝ}

namespace HighGrid

def control (D : Domain d) :
    ℕ → Cutoff d → List (Fin d) → (List (Fin d) → D.Bulk ℝ) → ℝ
  | 0, χ, l => fun g => ‖χ.act D (g l)‖ * (D.bulk univ ^ (1 / (2:ℝ))).toReal
  | n+1, χ, l => fun g => ∑ i,
      (control D n χ (i::l) g + control D n (χ.deriv i) l g)

theorem control_continuous (D : Domain d) (n : ℕ) (χ : Cutoff d) (l : List (Fin d)) :
    Continuous (control D n χ l) := by
  induction n generalizing χ l with
  | zero =>
    rw [control]
    exact (((χ.act D).continuous.comp (continuous_apply l)).norm).mul continuous_const
  | succ n ih =>
    rw [control]
    exact continuous_finsetSum _ fun _ _ => (ih _ _).add (ih _ _)

@[simp] theorem control_zero (D : Domain d) (n : ℕ) (χ : Cutoff d) (l : List (Fin d)) :
    control D n χ l 0 = 0 := by
  induction n generalizing χ l with
  | zero => simp [control]
  | succ n ih => simp [control,ih]

theorem control_nonneg (n : ℕ) (χ : Cutoff d) (l : List (Fin d))
    (g : List (Fin d) → D.Bulk ℝ) : 0 ≤ control D n χ l g := by
  induction n generalizing χ l with
  | zero => exact mul_nonneg (norm_nonneg _) ENNReal.toReal_nonneg
  | succ n ih =>
    rw [control]
    exact Finset.sum_nonneg fun _ _ => add_nonneg (ih _ _) (ih _ _)

theorem lintegral_weight (hF : D.SmoothTower U F) (hg : ∀ l, ⇑(g l) =ᵐ[D.bulk] F l)
    (n : ℕ) (χ : Cutoff d) (l : List (Fin d)) :
    (∫⁻ x, weight D F n χ l x) ≤ ENNReal.ofReal (control D n χ l g) := by
  induction n generalizing χ l with
  | zero =>
    have hv : D.bulk univ ≠ ⊤ := by
      rw [bulk,Measure.restrict_apply_univ]
      exact ((measure_mono subset_closure).trans_lt D.compact_closure.measure_lt_top).ne
    have he : ⇑(χ.act D (g l)) =ᵐ[D.bulk] (fun y => χ.val y • F l y) := by
      refine (χ.act_ae _).trans ?_
      filter_upwards [hg l] with y hy
      rw [hy]
    rw [weight,lintegral_indicator D.isOpen.measurableSet,control, ENNReal.ofReal_mul (norm_nonneg _),
      ofReal_norm,Lp.eNorm_def,ENNReal.ofReal_toReal (ENNReal.rpow_lt_top_of_nonneg
        (by norm_num : (0:ℝ) ≤ 1/2) hv).ne]
    change (∫⁻ x, ‖χ.val x • F l x‖ₑ ∂D.bulk) ≤ _
    rw [← eLpNorm_one_eq_lintegral_eNorm (f := fun x => χ.val x • F l x)
      ((χ.smooth.continuous.smul (hF.smooth l).continuous).aestronglyMeasurable),
      ← eLpNorm_congr_ae he]
    refine (eLpNorm_le_eLpNorm_mul_rpow_measure_univ_of_pos
      (by norm_num : (1:ℝ≥0∞) ≤ 2) (by norm_num)).trans_eq ?_
    norm_num
  | succ n ih =>
    rw [weight,lintegral_finsetSum _
      (f := fun j y => weight D F n χ (j::l) y + weight D F n (χ.deriv j) l y)
      (fun j _ => (measurable_weight hF _ _ _).add (measurable_weight hF _ _ _)),
      control,ENNReal.ofReal_sum_of_nonneg (fun i _ =>
        add_nonneg (control_nonneg _ _ _ g) (control_nonneg _ _ _ g))]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [lintegral_add_left (measurable_weight hF _ _ _),
      ENNReal.ofReal_add (control_nonneg _ _ _ g) (control_nonneg _ _ _ g)]
    exact add_le_add (ih _ _) (ih _ _)

theorem bound (hU : D.GridPatch U) (hF : D.SmoothTower U F) (hg : ∀ l, ⇑(g l) =ᵐ[D.bulk] F l)
    (χ : Cutoff d) (hs : tsupport χ.val ⊆ U) (l : List (Fin d))
    (x : Point d) (hx : x ∈ closure D.carrier) :
    ‖χ.val x • F l x‖ ≤ control D d χ l g := by
  obtain ⟨R,hR⟩ := hU
  refine closure_minimal (s := D.carrier) ?_ (isClosed_le
    (χ.smooth.continuous.smul (hF.smooth l).continuous).norm continuous_const) hx
  intro y hy
  have H := marginal R hR hF Finset.univ χ hs l ((frame R).symm y)
  simp only [Finset.card_univ,Fintype.card_fin,lmarginal_univ,
    ContinuousLinearEquiv.apply_symm_apply] at H
  rw [← volume_pi,weight,indicator_of_mem hy] at H
  simp only [comp_apply] at H
  rw [(frame_volume R).lintegral_comp (measurable_weight hF _ _ _)] at H
  apply (ENNReal.ofReal_le_ofReal_iff (control_nonneg d χ l g)).mp
  rw [ofReal_norm]
  exact H.trans (lintegral_weight hF hg _ _ _)

end HighGrid

end NavierStokes.Domain
