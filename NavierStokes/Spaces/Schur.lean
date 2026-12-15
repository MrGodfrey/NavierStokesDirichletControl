module

public import NavierStokes.Spaces.SchurKernel
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Schur's estimate for the smoothing of pushed velocities

The input velocity already includes the derivative of the deformation.
The L² estimate even holds on the full output space, independently of
the smoothing radius. The proof integrates a weighted square inequality
and uses the unit mass of every column.
-/

@[expose] public section

open Set MeasureTheory Filter

namespace NavierStokes.Domain

noncomputable section

variable {d : ℕ} (D : Domain d) (v : D.Velocity) {Φ : Point d → Point d}

def schurPush (Φ : Point d → Point d) (ρ : Point d → ℝ) (y : Point d) : Point d :=
  ∫ x, ρ (y - Φ x) • v x ∂D.bulk

private theorem schur_weighted_square {M : ℝ} (hM : 0 < M)
    (w : Point d → ℝ) (hw : ∀ x, 0 ≤ w x)
    (hm : (∫ x, w x ∂D.bulk) ≤ M) (hi : Integrable w D.bulk)
    (hi' : Integrable (fun x => w x • v x) D.bulk)
    (hi'' : Integrable (fun x => w x * ‖v x‖^2) D.bulk) :
    ‖∫ x, w x • v x ∂D.bulk‖^2 ≤ M * ∫ x, w x * ‖v x‖^2 ∂D.bulk := by
  let a := ‖∫ x, w x • v x ∂D.bulk‖
  have ha : 0 ≤ a := norm_nonneg _
  have h := mul_le_mul_of_nonneg_left
    (norm_integral_le_integral_norm (fun x => w x • v x) (μ := D.bulk))
    (show 0 ≤ 2*M*a by positivity)
  change 2*M*a*a ≤ _ at h
  rw [← integral_const_mul] at h
  have H : 2*M*a*a ≤ ∫ x, M^2 * (w x * ‖v x‖^2) + w x * a^2 ∂D.bulk := by
    apply h.trans
    refine integral_mono (hi'.norm.const_mul _) ((hi''.const_mul _).add (hi.mul_const _))
      (fun x => ?_)
    rw [norm_smul, Real.norm_of_nonneg (hw x)]
    linarith only [mul_nonneg (hw x) (sq_nonneg (M*‖v x‖ - a))]
  rw [integral_add (hi''.const_mul _) (hi.mul_const _), integral_const_mul, integral_mul_const] at H
  change a^2 ≤ _
  apply le_of_mul_le_mul_left _ hM
  linarith only [H, mul_le_mul_of_nonneg_right hm (sq_nonneg a)]

theorem schur_integrable (hΦ : Continuous Φ) (k : Kernel d) (y : Point d) :
    Integrable (fun x => k.weight (y - Φ x) • v x) D.bulk := by
  let : IsFiniteMeasure D.bulk :=
    isFiniteMeasure_restrict.mpr D.bounded.measure_lt_top.ne
  obtain ⟨C,hC⟩ := k.compact.exists_bound_of_continuous k.smooth.continuous
  have hc : Continuous (fun x => k.weight (y - Φ x)) :=
    k.smooth.continuous.comp (continuous_const.sub hΦ)
  exact ((Lp.memLp v).integrable (by norm_num)).bdd_smul C hc.aestronglyMeasurable
    (Eventually.of_forall fun x => hC _)

theorem schur_pointwise (hΦ : Continuous Φ) (k : Kernel d) (y : Point d)
    {M : ℝ} (hM : 0 < M) (hm : (∫ x, k.weight (y - Φ x) ∂D.bulk) ≤ M) :
    ‖D.schurPush v Φ k.weight y‖^2 ≤ M * ∫ x, k.weight (y - Φ x) * ‖v x‖^2 ∂D.bulk := by
  have hc : Continuous (fun x => k.weight (y - Φ x)) :=
    k.smooth.continuous.comp (continuous_const.sub hΦ)
  obtain ⟨C,hC⟩ := k.compact.exists_bound_of_continuous k.smooth.continuous
  have hi := (memLp_two_iff_integrable_sq_norm (Lp.memLp v).aestronglyMeasurable).mp (Lp.memLp v)
  exact D.schur_weighted_square v hM _ (fun x => k.nonneg _) hm
    ((hc.continuousOn.integrableOn_compact D.compact_closure).mono_set subset_closure)
    (D.schur_integrable v hΦ k y)
    (hi.bdd_mul hc.aestronglyMeasurable (Eventually.of_forall fun x => hC _))

theorem schur_measurable (hΦ : Continuous Φ) (k : Kernel d) :
    StronglyMeasurable (D.schurPush v Φ k.weight) := by
  have hc : Continuous (fun p : Point d × Point d => k.weight (p.2 - Φ p.1)) :=
    k.smooth.continuous.comp (continuous_snd.sub (hΦ.comp continuous_fst))
  exact StronglyMeasurable.integral_prod_left
    (f := fun x y => k.weight (y - Φ x) • v x)
    (hc.stronglyMeasurable.smul ((Lp.stronglyMeasurable v).comp_measurable measurable_fst))

theorem schur_energy_prod (hΦ : Continuous Φ) (k : Kernel d) :
    Integrable (Function.uncurry (fun x y => k.weight (y - Φ x) * ‖v x‖^2))
      (D.bulk.prod volume) := by
  have hc : Continuous (fun p : Point d × Point d => k.weight (p.2 - Φ p.1)) :=
    k.smooth.continuous.comp (continuous_snd.sub (hΦ.comp continuous_fst))
  have hs : StronglyMeasurable (Function.uncurry (fun x y => k.weight (y - Φ x) * ‖v x‖^2)) :=
    hc.stronglyMeasurable.mul
      (((Lp.stronglyMeasurable v).comp_measurable measurable_fst).norm.pow 2)
  refine (integrable_prod_iff hs.aestronglyMeasurable).mpr
    ⟨Eventually.of_forall fun x => (k.integrable_weight.comp_sub_right (Φ x)).mul_const (‖v x‖^2), ?_⟩
  have hn (x y) := mul_nonneg (k.nonneg (y - Φ x)) (sq_nonneg ‖v x‖)
  simp only [Function.uncurry_apply_pair, Real.norm_of_nonneg (hn _ _), integral_mul_const,
    schur_column, one_mul]
  exact (memLp_two_iff_integrable_sq_norm (Lp.memLp v).aestronglyMeasurable).mp (Lp.memLp v)

theorem schur_all (hΦ : Continuous Φ) (k : Kernel d) {M : ℝ} (hM : 0 < M)
    (hm : ∀ y, (∫ x, k.weight (y - Φ x) ∂D.bulk) ≤ M) :
    MemLp (D.schurPush v Φ k.weight) 2 volume ∧
      (∫ y, ‖D.schurPush v Φ k.weight y‖^2) ≤ M * ‖v‖^2 := by
  have hi := D.schur_energy_prod v hΦ k
  have hb := hi.integral_prod_right.const_mul M
  have hp (y) := D.schur_pointwise v hΦ k y hM (hm y)
  have hs := (D.schur_measurable v hΦ k).aestronglyMeasurable (μ := volume)
  have hsq : Integrable (fun y => ‖D.schurPush v Φ k.weight y‖^2) volume := by
    apply hb.mono' (hs.norm.pow 2)
    exact Eventually.of_forall fun y => (Real.norm_of_nonneg (sq_nonneg _)).trans_le (hp y)
  refine ⟨(memLp_two_iff_integrable_sq_norm hs).mpr hsq, ?_⟩
  apply (integral_mono hsq hb hp).trans
  simp only [Function.uncurry_apply_pair, integral_const_mul]
  rw [← integral_integral_swap hi]
  simp only [integral_mul_const, schur_column, one_mul, l2_norm_sq, le_refl]

variable [NeZero d] {ε : ℝ}

theorem schur_memLp (hΦ : Continuous Φ) (ha : AntilipschitzWith 2 Φ) (hε : 0 < ε) :
    MemLp (D.schurPush v Φ (standardKernel d hε).weight) 2 D.bulk :=
  (D.schur_all v hΦ _ (by positivity) (D.schur_row hΦ ha hε)).1.mono_measure
    Measure.restrict_le_self

theorem schur_bound (hΦ : Continuous Φ) (ha : AntilipschitzWith 2 Φ) (hε : 0 < ε) :
    (∫ y, ‖D.schurPush v Φ (standardKernel d hε).weight y‖^2 ∂D.bulk) ≤
      8 ^ d * ‖v‖^2 := by
  obtain ⟨h, hb⟩ := D.schur_all v hΦ _ (by positivity) (D.schur_row hΦ ha hε)
  exact (setIntegral_le_integral ((memLp_two_iff_integrable_sq_norm
    h.aestronglyMeasurable).mp h) (Eventually.of_forall fun _ => sq_nonneg _)).trans hb

def schurOperator (hΦ : Continuous Φ) (ha : AntilipschitzWith 2 Φ) (hε : 0 < ε) :
    D.Velocity := (D.schur_memLp v hΦ ha hε).toLp _

theorem schurOperator_ae (hΦ : Continuous Φ) (ha : AntilipschitzWith 2 Φ) (hε : 0 < ε) :
    ⇑(D.schurOperator v hΦ ha hε) =ᵐ[D.bulk] D.schurPush v Φ (standardKernel d hε).weight :=
  (D.schur_memLp v hΦ ha hε).coeFn_toLp

theorem schurOperator_norm (hΦ : Continuous Φ) (ha : AntilipschitzWith 2 Φ) (hε : 0 < ε) :
    ‖D.schurOperator v hΦ ha hε‖ ≤ Real.sqrt (8 ^ d) * ‖v‖ := by
  have he : ‖D.schurOperator v hΦ ha hε‖^2 ≤ 8 ^ d * ‖v‖^2 := by
    rw [l2_norm_sq]
    refine le_trans (le_of_eq (integral_congr_ae ?_)) (D.schur_bound v hΦ ha hε)
    filter_upwards [D.schurOperator_ae v hΦ ha hε] with y hy
    rw [hy]
  simpa only [Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 8 ^ d),
    Real.sqrt_sq (norm_nonneg _)] using Real.le_sqrt_of_sq_le he

omit [NeZero d] in
theorem schurPush_add (u : D.Velocity) (hΦ : Continuous Φ) (k : Kernel d) (y : Point d) :
    D.schurPush (v + u) Φ k.weight y =
      D.schurPush v Φ k.weight y + D.schurPush u Φ k.weight y := by
  unfold schurPush
  rw [← integral_add (D.schur_integrable v hΦ k y) (D.schur_integrable u hΦ k y)]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_add v u] with x hx
  rw [hx, Pi.add_apply, smul_add]

omit [NeZero d] in
theorem schurPush_smul (r : ℝ) (Φ : Point d → Point d) (ρ : Point d → ℝ) (y : Point d) :
    D.schurPush (r • v) Φ ρ y = r • D.schurPush v Φ ρ y := by
  unfold schurPush
  rw [← integral_smul]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_smul r v] with x hx
  rw [hx, Pi.smul_apply, smul_comm]

def schurLinear (hΦ : Continuous Φ) (ha : AntilipschitzWith 2 Φ) (hε : 0 < ε) :
    D.Velocity →ₗ[ℝ] D.Velocity where
  toFun u := D.schurOperator u hΦ ha hε
  map_add' u w := by
    apply Lp.ext
    filter_upwards [D.schurOperator_ae (u+w) hΦ ha hε,
      Lp.coeFn_add (D.schurOperator u hΦ ha hε) (D.schurOperator w hΦ ha hε),
      D.schurOperator_ae u hΦ ha hε, D.schurOperator_ae w hΦ ha hε]
      with y hy he hu hw
    rw [hy, he, Pi.add_apply, hu, hw, D.schurPush_add u w hΦ]
  map_smul' r u := by
    apply Lp.ext
    filter_upwards [D.schurOperator_ae (r • u) hΦ ha hε,
      Lp.coeFn_smul r (D.schurOperator u hΦ ha hε), D.schurOperator_ae u hΦ ha hε]
      with y hy he hu
    rw [RingHom.id_apply, hy, he, Pi.smul_apply, hu, D.schurPush_smul]

def schurCLM (hΦ : Continuous Φ) (ha : AntilipschitzWith 2 Φ) (hε : 0 < ε) :
    D.Velocity →L[ℝ] D.Velocity :=
  (D.schurLinear hΦ ha hε).mkContinuous (Real.sqrt (8 ^ d))
    (fun u => D.schurOperator_norm u hΦ ha hε)

theorem schurCLM_apply (hΦ : Continuous Φ) (ha : AntilipschitzWith 2 Φ) (hε : 0 < ε) :
    D.schurCLM hΦ ha hε v = D.schurOperator v hΦ ha hε := rfl

theorem schurCLM_norm (hΦ : Continuous Φ) (ha : AntilipschitzWith 2 Φ) (hε : 0 < ε) :
    ‖D.schurCLM hΦ ha hε‖ ≤ Real.sqrt (8 ^ d) :=
  ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
    (fun u => D.schurOperator_norm u hΦ ha hε)

end
end NavierStokes.Domain
