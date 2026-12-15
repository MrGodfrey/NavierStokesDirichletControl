module

public import NavierStokes.Stokes.Cauchy
public import NavierStokes.Energy.FixedPoint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Linear maps on initial data and forcing, and short-interval L² estimates -/

@[expose] public section

open Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology NNReal
noncomputable section
namespace NavierStokes.Strong

abbrev Force (H : Type*) [NormedAddCommGroup H] (a b : ℝ) := Lp H 2 (timeMeasure a b)
abbrev Data (V H : Type*) [NormedAddCommGroup H] (a b : ℝ) := V × Force H a b

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {a b : ℝ}

theorem linear_of_sub (F : X → Y) (hsub : ∀ x y, F (x-y) = F x - F y)
    (h : ∀ x, ‖F x‖ ≤ 2 * ‖x‖) :
    ∃ A : X →L[ℝ] Y, ‖A‖ ≤ 2 ∧ ∀ x, A x = F x := by
  let L : X →+ Y := AddMonoidHom.mk' F (fun x y => by
    have he := hsub (x+y) y
    rw [add_sub_cancel_right] at he
    exact (eq_sub_iff_add_eq.mp he).symm)
  have hl : LipschitzWith 2 F := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [dist_eq_norm,dist_eq_norm,← hsub]
    simpa using h (x-y)
  exact ⟨L.toRealLinearMap hl.continuous,ContinuousLinearMap.opNorm_le_bound _
    (by norm_num) h,fun _ => rfl⟩

omit [NormedSpace ℝ X] [NormedSpace ℝ Y]

def path (hab : a ≤ b) (W : C(Icc a b,X)) : ℝ → X := IccExtend hab W

theorem path_apply (hab : a ≤ b) (W : C(Icc a b,X)) {t : ℝ} (ht : t ∈ Icc a b) :
    path hab W t = W ⟨t,ht⟩ := IccExtend_of_mem hab W ht

theorem path_bound (hab : a ≤ b) (W : C(Icc a b,X)) (t : ℝ) :
    ‖path hab W t‖ ≤ ‖W‖ := W.norm_coe_le_norm _

theorem path_continuous (hab : a ≤ b) (W : C(Icc a b,X)) :
    Continuous (path hab W) := W.continuous.Icc_extend'

theorem norm_const (hab : a ≤ b) {K : ℝ} (hK : 0 ≤ K) :
    ‖Lp.const 2 (timeMeasure a b) K‖ = K * Real.sqrt (b-a) := by
  have hm : (timeMeasure a b).real univ = b-a := by
    simp only [timeMeasure,measureReal_def,Measure.restrict_apply_univ]
    exact Real.volume_real_Ioo.trans (max_eq_left (sub_nonneg.mpr hab))
  rw [Lp.norm_const' _ _ _ (by norm_num) (by norm_num),hm,Real.norm_of_nonneg hK,
    Real.sqrt_eq_rpow]
  norm_num

theorem norm_dominated (hab : a ≤ b) {f : ℝ → X} (g : Force Y a b)
    {ε K : ℝ} (he : 0 ≤ ε) (hK : 0 ≤ K)
    (hf : AEStronglyMeasurable f (timeMeasure a b))
    (h : ∀ᵐ t ∂timeMeasure a b, ‖f t‖ ≤ ε * ‖g t‖ + K) :
    ∃ F : Force X a b, F =ᵐ[timeMeasure a b] f ∧
      ‖F‖ ≤ ε * ‖g‖ + K * Real.sqrt (b-a) := by
  have hm := ((Lp.memLp g).norm.const_smul ε).add (memLp_const K)
  have hb := hm.mono' hf h
  refine ⟨hb.toLp _,hb.coeFn_toLp,?_⟩
  have hle : ‖hb.toLp _‖ ≤ ‖hm.toLp _‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [hb.coeFn_toLp,hm.coeFn_toLp,h] with t h₁ h₂ h₃
    rw [h₁,h₂,Real.norm_eq_abs]
    exact h₃.trans (le_abs_self _)
  refine hle.trans ?_
  rw [MemLp.toLp_add ((Lp.memLp g).norm.const_smul ε) (memLp_const K),
    MemLp.toLp_const_smul ε (Lp.memLp g).norm,MemLp.toLp_const]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,Real.norm_of_nonneg he,norm_const hab hK,Lp.norm_toLp,
    eLpNorm_norm _ (Lp.memLp g).aestronglyMeasurable,← Lp.norm_toLp _ (Lp.memLp g)]
  have heq : (Lp.memLp g).toLp _ = g := Lp.ext (Lp.memLp g).coeFn_toLp
  rw [heq]

end NavierStokes.Strong
