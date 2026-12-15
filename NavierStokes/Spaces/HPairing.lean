module

public import NavierStokes.Spaces.HField
public import NavierStokes.Spaces.Schur
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Testing an inwardly shifted smoothing kernel against a continuous field

Column mass on the domain is one when every translated support remains inside.
This gives a uniform bound on the error in pairings against a continuous test.
-/

@[expose] public section

open Set MeasureTheory Filter Metric
open scoped ContDiff RealInnerProductSpace Pointwise Topology

noncomputable section

namespace NavierStokes.Domain

variable {d : ℕ} (D : Domain d) (u : D.Velocity) {Φ : Point d → Point d}

private theorem velocity_integrable : Integrable u D.bulk := by
  have : IsFiniteMeasure D.bulk := isFiniteMeasure_restrict.mpr D.bounded.measure_lt_top.ne
  exact (Lp.memLp u).integrable (by norm_num)

variable (k : Kernel d) {G : Point d → Point d} (hG : Continuous G)

include hG in
theorem schur_test_prod (hΦ : Continuous Φ) :
    Integrable (Function.uncurry fun x y => k.weight (y - Φ x) * ⟪G y,u x⟫)
      (D.bulk.prod D.bulk) := by
  have : IsFiniteMeasure D.bulk := isFiniteMeasure_restrict.mpr D.bounded.measure_lt_top.ne
  have hg := (D.continuous_mem_bulk hG).integrable (by norm_num)
  have hi : Integrable (fun z : Point d × Point d => ⟪G z.2,u z.1⟫)
      (D.bulk.prod D.bulk) := by
    apply ((D.velocity_integrable u).norm.mul_prod hg.norm).mono'
      ((hG.comp continuous_snd).aestronglyMeasurable.inner
        ((Lp.stronglyMeasurable u).comp_measurable measurable_fst).aestronglyMeasurable)
    exact ae_of_all _ fun z => (norm_inner_le_norm _ _).trans_eq (mul_comm _ _)
  obtain ⟨C,hC⟩ := k.compact.exists_bound_of_continuous k.smooth.continuous
  have hc : Continuous (fun z : Point d × Point d => k.weight (z.2 - Φ z.1)) :=
    k.smooth.continuous.comp (continuous_snd.sub (hΦ.comp continuous_fst))
  exact hi.bdd_mul hc.aestronglyMeasurable (ae_of_all _ fun _ => hC _)

theorem schur_column_inside
    (hs : Φ '' closure D.carrier + tsupport k.weight ⊆ D.carrier)
    {x : Point d} (hx : x ∈ D.carrier) :
    (∫ y, k.weight (y - Φ x) ∂D.bulk) = 1 := by
  rw [bulk,setIntegral_eq_integral_of_forall_compl_eq_zero,schur_column]
  intro y hy
  apply image_eq_zero_of_notMem_tsupport
  exact fun h => hy (hs (Set.mem_add.mpr ⟨Φ x,mem_image_of_mem _ (subset_closure hx),
    y - Φ x,h,add_sub_cancel _ _⟩))

include hG in
theorem schur_column_test (hs : Φ '' closure D.carrier + tsupport k.weight ⊆ D.carrier)
    {η : ℝ} {x : Point d} (hx : x ∈ D.carrier)
    (h : ∀ y ∈ D.carrier, k.weight (y - Φ x) ≠ 0 → ‖G y - G x‖ ≤ η) :
    ‖(∫ y, k.weight (y - Φ x) * ⟪G y,u x⟫ ∂D.bulk) - ⟪G x,u x⟫‖ ≤ η * ‖u x‖ := by
  have hk := (k.integrable_weight.comp_sub_right (Φ x)).integrableOn (s := D.carrier)
  have hcont : Continuous (fun y => k.weight (y - Φ x) * ⟪G y,u x⟫) :=
    (k.smooth.continuous.comp (continuous_id.sub continuous_const)).mul
      (hG.inner continuous_const)
  have hi : Integrable (fun y => k.weight (y - Φ x) * ⟪G y,u x⟫) D.bulk :=
    (hcont.continuousOn.integrableOn_compact D.compact_closure).mono_set subset_closure
  have hm := D.schur_column_inside k hs hx
  have he (a : ℝ) : (∫ y, k.weight (y - Φ x) * a ∂D.bulk) = a := by
    rw [integral_mul_const,hm,one_mul]
  rw [← he ⟪G x,u x⟫,← integral_sub hi (hk.mul_const _),← he (η * ‖u x‖)]
  apply norm_integral_le_of_norm_le (hk.mul_const _)
  filter_upwards [ae_restrict_mem D.isOpen.measurableSet] with y hy
  simp only [← mul_sub, ← inner_sub_left, norm_mul, Real.norm_of_nonneg (k.nonneg _)]
  by_cases hz : k.weight (y - Φ x) = 0
  · rw [hz,zero_mul,zero_mul]
  exact mul_le_mul_of_nonneg_left ((norm_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right (h y hy hz) (norm_nonneg _))) (k.nonneg _)

include hG in
theorem schur_test (hΦ : Continuous Φ)
    (hs : Φ '' closure D.carrier + tsupport k.weight ⊆ D.carrier)
    {η : ℝ} (h : ∀ x ∈ D.carrier, ∀ y ∈ D.carrier,
      k.weight (y - Φ x) ≠ 0 → ‖G y - G x‖ ≤ η)
    {v g : D.Velocity} (hv : ⇑v =ᵐ[D.bulk] D.schurPush u Φ k.weight) (hg : ⇑g =ᵐ[D.bulk] G) :
    ‖⟪g,v⟫ - ⟪g,u⟫‖ ≤ η * (∫ x, ‖u x‖ ∂D.bulk) := by
  have hi := D.schur_test_prod u k hG hΦ
  have he : ⟪g,v⟫ =
      ∫ x, ∫ y, k.weight (y - Φ x) * ⟪G y,u x⟫ ∂D.bulk ∂D.bulk := by
    rw [L2.inner_def,integral_integral_swap hi]
    apply integral_congr_ae
    filter_upwards [hv,hg] with y hy hm
    rw [hy,hm,schurPush,← integral_inner (D.schur_integrable u hΦ k y)]
    simp only [real_inner_smul_right]
  have hleft := hi.integral_prod_left
  simp only [Function.uncurry_apply_pair] at hleft
  rw [he,L2.inner_def,← integral_sub hleft (L2.integrable_inner g u),
    ← integral_const_mul]
  apply norm_integral_le_of_norm_le ((D.velocity_integrable u).norm.const_mul η)
  filter_upwards [hg,ae_restrict_mem D.isOpen.measurableSet] with x hx hx'
  rw [hx]
  exact D.schur_column_test u k hG hs hx' (h x hx')

variable [NeZero d]

/-- Ordinary continuous fields suffice to test a uniformly bounded family. -/
theorem continuous_approx {η : ℝ} (hη : 0 < η) :
    ∃ (g : D.Velocity) (G : Point d → Point d),
      Continuous G ∧ ⇑g =ᵐ[D.bulk] G ∧ ‖u-g‖ < η := by
  have hu := (continuous_shift (D.zeroExtend u)).continuousAt (x := 0)
  obtain ⟨r,hr,h⟩ := Metric.continuousAt_iff.mp hu (η/2) (half_pos hη)
  let k := standardKernel d (half_pos hr)
  refine ⟨k.approx u,k.mollify (D.zeroExtend u),(k.mollify_smooth _).continuous,k.approx_ae u,?_⟩
  rw [norm_sub_rev]
  refine lt_of_le_of_lt (k.approx_bound u (half_pos hη).le ?_) (half_lt_self hη)
  intro z hz
  rw [show tsupport k.weight = _ from standardKernel_support (d := d) (half_pos hr)] at hz
  have hz' : dist (-z) 0 < r := by
    rw [dist_zero_right,norm_neg,← dist_zero_right]
    exact (mem_closedBall.mp hz).trans_lt (half_lt_self hr)
  have H := h hz'
  rw [shift_zero,dist_eq_norm] at H
  exact H.le

/-- The estimate applies directly to the full L² test, by approximation in the
test variable only. No representative of the L² input needs to be continuous. -/
theorem schur_weak (v : D.Velocity) {η : ℝ} (hη : 0 < η) :
    ∃ r : ℝ, 0 < r ∧ ∀ {Φ : Point d → Point d} (hΦ : Continuous Φ)
      (ha : AntilipschitzWith 2 Φ) {ε : ℝ} (hε : 0 < ε),
      (∀ x ∈ D.carrier, dist (Φ x) x < r) → ε ≤ r →
      Φ '' closure D.carrier + tsupport (standardKernel d hε).weight ⊆ D.carrier →
      ‖⟪v,D.schurCLM hΦ ha hε u⟫ - ⟪v,u⟫‖ < η := by
  let M := Real.sqrt (8 ^ d) * ‖u‖ + ‖u‖
  have hM : 0 ≤ M := by unfold M; positivity
  obtain ⟨g,G,hG,hg,hvg⟩ := D.continuous_approx v
    (div_pos (half_pos hη) (add_pos_of_nonneg_of_pos hM one_pos))
  let L := ∫ x, ‖u x‖ ∂D.bulk
  have hL : 0 ≤ L := integral_nonneg fun _ => norm_nonneg _
  have he : 0 < η/2 / (L+1) := div_pos (half_pos hη) (by positivity)
  obtain ⟨r,hr,hc⟩ := Metric.uniformContinuousOn_iff.mp
    (D.compact_closure.uniformContinuousOn_of_continuous hG.continuousOn) _ he
  refine ⟨r/2,half_pos hr,?_⟩
  intro Φ hΦ ha ε hε hd he' hs
  let k := standardKernel d hε
  have hvar (x) (hx : x ∈ D.carrier) (y) (hy : y ∈ D.carrier)
      (hn : k.weight (y - Φ x) ≠ 0) : ‖G y - G x‖ ≤ η/2 / (L+1) := by
    have hb : dist y (Φ x) ≤ ε := by
      have hm := subset_tsupport _ hn
      rw [show tsupport k.weight = _ from standardKernel_support (d := d) hε,
        mem_closedBall,dist_zero_right] at hm
      rwa [dist_eq_norm]
    rw [← dist_eq_norm]
    apply (hc y (subset_closure hy) x (subset_closure hx) _).le
    linarith only [hd x hx,he',hb,dist_triangle y (Φ x) x]
  let w := D.schurCLM hΦ ha hε u
  have hw : ⇑w =ᵐ[D.bulk] D.schurPush u Φ k.weight := D.schurOperator_ae u hΦ ha hε
  have h1 : ‖⟪g,w⟫ - ⟪g,u⟫‖ ≤ η/2 := by
    apply (D.schur_test u k hG hΦ hs hvar hw hg).trans
    exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one : L ≤ L+1)
      he.le).trans_eq (div_mul_cancel₀ _ (by positivity))
  have h2 : ‖⟪v-g,w-u⟫‖ < η/2 := by
    have hm : ‖w-u‖ ≤ M := (norm_sub_le _ _).trans
      (add_le_add_left (D.schurOperator_norm u hΦ ha hε) _)
    apply (norm_inner_le_norm _ _).trans_lt
    exact (mul_le_mul_of_nonneg_left (hm.trans (le_add_of_nonneg_right zero_le_one))
      (norm_nonneg _)).trans_lt ((lt_div_iff₀ (by positivity : 0 < M+1)).mp hvg)
  rw [← inner_sub_right] at h1 ⊢
  have heq : ⟪v,w-u⟫ = ⟪v-g,w-u⟫ + ⟪g,w-u⟫ := by rw [inner_sub_left,sub_add_cancel]
  change ‖⟪v,w-u⟫‖ < η
  rw [heq]
  exact (norm_add_le _ _).trans_lt ((add_lt_add_of_lt_of_le h2 h1).trans_eq (add_halves η))

end NavierStokes.Domain
