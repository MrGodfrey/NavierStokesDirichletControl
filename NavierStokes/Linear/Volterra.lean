module

public import NavierStokes.Linear.Weight
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# A Volterra fixed point on a whole compact interval
-/

@[expose] public section

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology NNReal

noncomputable section

namespace NavierStokes.Linear

variable {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] {a b M : ℝ}

namespace Volterra

def up (M : ℝ) (u : C(Icc a b,V)) : C(Icc a b,V) :=
  ⟨fun t => weight a M t • u t,
    ((weight_continuous a M).comp (continuous_subtype_val (p := fun x => x ∈ Icc a b))).smul u.continuous⟩

def down (M : ℝ) (u : C(Icc a b,V)) : C(Icc a b,V) :=
  ⟨fun t => (weight a M t)⁻¹ • u t,
    (((weight_continuous a M).comp (continuous_subtype_val (p := fun x => x ∈ Icc a b))).inv₀
      (fun t : Icc a b => (weight_pos a M t.val).ne')).smul u.continuous⟩

theorem up_down (M : ℝ) (u : C(Icc a b,V)) : up M (down M u) = u := by
  ext t
  exact smul_inv_smul₀ (weight_pos a M t).ne' (u t)

theorem down_up (M : ℝ) (u : C(Icc a b,V)) : down M (up M u) = u := by
  ext t
  exact inv_smul_smul₀ (weight_pos a M t).ne' (u t)

theorem up_dist (M : ℝ) (u v : C(Icc a b,V)) (t : Icc a b) :
    dist (up M u t) (up M v t) ≤ weight a M t * dist u v := by
  rw [dist_eq_norm]
  change ‖weight a M t • u t - weight a M t • v t‖ ≤ _
  rw [← smul_sub,norm_smul,Real.norm_of_nonneg (weight_pos a M t).le,← dist_eq_norm]
  exact mul_le_mul_of_nonneg_left (ContinuousMap.dist_apply_le_dist t) (weight_pos a M t).le

theorem up_bound (M : ℝ) (u : C(Icc a b,V)) : ‖up M u‖ ≤ weight a M b * ‖u‖ := by
  apply ((up M u).norm_le (mul_nonneg (weight_pos a M b).le (norm_nonneg _))).mpr
  intro t
  change ‖weight a M t • u t‖ ≤ _
  rw [norm_smul,Real.norm_of_nonneg (weight_pos a M t).le]
  exact mul_le_mul (weight_mono a M t.property.2) (u.norm_coe_le_norm _) (norm_nonneg _)
    (weight_pos a M b).le

theorem down_bound (M : ℝ) (u : C(Icc a b,V)) : ‖down M u‖ ≤ ‖u‖ := by
  apply ((down M u).norm_le (norm_nonneg _)).mpr
  intro t
  change ‖(weight a M t)⁻¹ • u t‖ ≤ _
  rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (weight_pos a M t).le),
    inv_mul_le_iff₀ (weight_pos a M t)]
  exact (u.norm_coe_le_norm _).trans (le_mul_of_one_le_left (norm_nonneg _)
    (weight_ge M t.property.1))

end Volterra

open Volterra

def Volterra (H : Type*) [NormedAddCommGroup H] (M : ℝ)
    (F : C(Icc a b,V) → C(Icc a b,V)) : Prop :=
  ∀ u v, ∃ f : ℝ → H, MemLp f 2 (timeMeasure a b) ∧
    (∀ r (hr : r ∈ Icc a b), ‖f r‖ ≤ M * dist (u ⟨r,hr⟩) (v ⟨r,hr⟩)) ∧
    ∀ t : Icc a b, ‖F u t - F v t‖^2 ≤ ∫ r in a..t.val, ‖f r‖^2

variable {F : C(Icc a b,V) → C(Icc a b,V)}

theorem Volterra.contracting (h : Volterra H M F) (hm : 0 ≤ M) :
    ContractingWith (1/2 : ℝ≥0) (fun u => down M (F (up M u))) := by
  refine ⟨by norm_num,LipschitzWith.of_dist_le_mul fun u v => ?_⟩
  rw [NNReal.coe_div,NNReal.coe_one,NNReal.coe_ofNat]
  apply (ContinuousMap.dist_le (by positivity)).mpr
  intro t
  obtain ⟨f,hf,hb,he⟩ := h (up M u) (up M v)
  rw [dist_eq_norm]
  change ‖(weight a M t)⁻¹ • F (up M u) t - (weight a M t)⁻¹ • F (up M v) t‖ ≤ _
  rw [← smul_sub]
  refine weighted_estimate t.property dist_nonneg hf ?_ (he t)
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
  have hr' := Ioo_subset_Icc_self hr
  rw [mul_assoc]
  exact (hb r hr').trans (mul_le_mul_of_nonneg_left (up_dist M u v ⟨r,hr'⟩) hm)

variable [CompleteSpace V]

theorem Volterra.existsUnique (h : Volterra H M F) (hm : 0 ≤ M) :
    ∃! w, F w = w := by
  have hc := h.contracting hm
  let u := ContractingWith.fixedPoint _ hc
  have hu : down M (F (up M u)) = u := hc.fixedPoint_isFixedPt
  refine ⟨up M u,?_,?_⟩
  · have he := congrArg (up M) hu
    rwa [up_down] at he
  · intro w hw
    have he : down M w = u := hc.fixedPoint_unique (by
      change down M (F (up M (down M w))) = down M w
      rw [up_down,hw])
    rw [← he,up_down]

omit [CompleteSpace V] in
theorem Volterra.bound (h : Volterra H M F) (hm : 0 ≤ M)
    {w : C(Icc a b,V)} (hw : F w = w) :
    ‖w‖ ≤ weight a M b * (2 * ‖F 0‖) := by
  have hc := h.contracting hm
  have hf : Function.IsFixedPt (fun u => down M (F (up M u))) (down M w) := by
    change down M (F (up M (down M w))) = down M w
    rw [up_down,hw]
  have hb := hc.dist_le_of_fixedPoint 0 hf
  have h0 : up M (0 : C(Icc a b,V)) = 0 := by
    ext t
    exact smul_zero _
  simp only [h0,dist_zero_left,NNReal.coe_div,NNReal.coe_one,NNReal.coe_ofNat] at hb
  rw [show (1 - 1/2 : ℝ) = 1/2 by norm_num, div_div_eq_mul_div,div_one] at hb
  have he : ‖down M w‖ ≤ 2 * ‖F 0‖ := by linarith only [hb,down_bound M (F 0)]
  have hu := up_bound M (down M w)
  rw [up_down] at hu
  exact hu.trans (mul_le_mul_of_nonneg_left he (weight_pos _ _ _).le)

end NavierStokes.Linear
