module

public import NavierStokes.Spaces.Convection
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Cancellation of the physical convective form

For a solenoidal advecting field the inner product of two smooth test
fields is an admissible scalar test. Compact jets approximating the two
other fields need not be solenoidal.
-/

@[expose] public section

open Set MeasureTheory Filter
open scoped ContDiff Topology RealInnerProductSpace

noncomputable section

namespace NavierStokes.Domain

variable {d : ℕ} (D : Domain d)

/-- The distributional solenoidality test in integral form. -/
theorem divFree_test {u : D.Velocity} (hu : D.DivFree u)
    {φ : Point d → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ D.carrier) :
    (∫ x, ⟪gradient φ x, u x⟫ ∂D.bulk) = 0 := by
  have hcont : Continuous (gradient φ) :=
    (InnerProductSpace.toDual ℝ (Point d)).symm.continuous.comp
      (hφ.continuous_fderiv (by simp))
  have hcs : HasCompactSupport (gradient φ) :=
    (hc.fderiv ℝ).comp_left ((InnerProductSpace.toDual ℝ (Point d)).symm.map_zero)
  have hmem : MemLp (gradient φ) 2 D.bulk := hcont.memLp_of_hasCompactSupport hcs
  have htest : hmem.toLp _ ∈ D.testGradients D.carrier :=
    ⟨φ, hφ, hc, hs, hmem.coeFn_toLp⟩
  have he := (Submodule.mem_orthogonal _ _).mp hu _ (Submodule.subset_span htest)
  rw [L2.inner_def] at he
  refine Eq.trans (integral_congr_ae ?_) he
  filter_upwards [hmem.coeFn_toLp] with x hx
  rw [hx]

theorem mixedTrilinear_skew_compact {u : D.Velocity} (hu : D.DivFree u)
    {a b c : D.VelocityFour} (ha : ⇑a =ᵐ[D.bulk] ⇑u)
    {v w : D.Jet (Point d)} (hv : v ∈ D.compactJets (Point d)) (hw : w ∈ D.compactJets (Point d))
    (hb : ⇑b =ᵐ[D.bulk] ⇑v.fst) (hc : ⇑c =ᵐ[D.bulk] ⇑w.fst) :
    D.mixedTrilinear a v.snd c = -D.mixedTrilinear a w.snd b := by
  obtain ⟨f, hf, hfc, hfs⟩ := hv
  obtain ⟨g, hg, _, _⟩ := hw
  let φ := fun x => ⟪f x, g x⟫
  have hs : Function.support φ ⊆ Function.support f := by
    intro x hx hfx
    exact hx (by simp [φ, hfx])
  have he := D.divFree_test hu (hf.1.inner ℝ hg.1) (hfc.mono hs)
    ((closure_mono hs).trans hfs)
  let F := fun i x => a x i * ⟪v.snd i x, c x⟫
  let G := fun i x => a x i * ⟪w.snd i x, b x⟫
  have hF (i : Fin d) : Integrable (F i) D.bulk := D.convection_integrable i a (v.snd i) c
  have hG (i : Fin d) : Integrable (G i) D.bulk := D.convection_integrable i a (w.snd i) b
  rw [eq_neg_iff_add_eq_zero, D.mixedTrilinear_apply, D.mixedTrilinear_apply,
    ← Finset.sum_add_distrib]
  calc
    _ = ∑ i, ∫ x, F i x + G i x ∂D.bulk :=
      Finset.sum_congr rfl (fun i _ => (integral_add (hF i) (hG i)).symm)
    _ = ∫ x, ∑ i, (F i x + G i x) ∂D.bulk :=
      (integral_finsetSum Finset.univ (fun i _ => (hF i).add (hG i))).symm
    _ = 0 := by
      refine Eq.trans (integral_congr_ae ?_) he
      filter_upwards [ha, hb.trans hf.2.1, hc.trans hg.2.1,
        eventually_all.mpr hf.2.2, eventually_all.mpr hg.2.2] with x hua hvb hwc hv' hw'
      rw [inner_gradient_left]
      conv_rhs => rw [← sum_axis (u x), map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [F, G]
      rw [hua, hvb, hwc, hv' i, hw' i, map_smul, smul_eq_mul,
        fderiv_inner_apply ℝ (hf.1.differentiable (by simp) x) (hg.1.differentiable (by simp) x),
        ← mul_add, add_comm, real_inner_comm (f x)]

/-- Simultaneous approximation in L⁴ for the fields and L² for the
derivatives, with no smooth divergence-free density assumption. -/
theorem compactJets_four_approx (hd : d = 2 ∨ d = 3)
    {z : D.Jet (Point d)} (hz : z ∈ closure (D.compactJets (Point d)))
    {v : D.VelocityFour} (hv : ⇑v =ᵐ[D.bulk] ⇑z.fst) :
    ∃ (y : ℕ → D.Jet (Point d)) (b : ℕ → D.VelocityFour),
      (∀ n, y n ∈ D.compactJets (Point d)) ∧ (∀ n, ⇑(b n) =ᵐ[D.bulk] ⇑(y n).fst) ∧
      Tendsto (fun n => (y n).snd) atTop (𝓝 z.snd) ∧ Tendsto b atTop (𝓝 v) := by
  obtain ⟨y, hy, ht⟩ := mem_closure_iff_seq_limit.mp hz
  have hm (n : ℕ) : MemLp (y n).fst 4 D.bulk :=
    (D.eLpNorm_four_compact hd (hy n)).trans_lt ENNReal.ofReal_lt_top
  let b := fun n => (hm n).toLp _
  have hb (n : ℕ) : ⇑(b n) =ᵐ[D.bulk] ⇑(y n).fst := (hm n).coeFn_toLp
  refine ⟨y, b, hy, hb, ((WithLp.continuous_snd _ _ _).tendsto z).comp ht, ?_⟩
  let B := fun a : D.Jet (Point d) =>
    interpolationConst d * ‖a.fst‖ ^ (1 - (d : ℝ) / 4) * ‖a.snd‖ ^ ((d : ℝ) / 4)
  have hp : 0 < 1 - (d : ℝ) / 4 := by rcases hd with rfl | rfl <;> norm_num
  have hq : 0 < (d : ℝ) / 4 := by rcases hd with rfl | rfl <;> norm_num
  have hB : Continuous B :=
    (continuous_const.mul ((WithLp.continuous_fst _ _ _).norm.rpow_const
      (fun _ => Or.inr hp.le))).mul ((WithLp.continuous_snd _ _ _).norm.rpow_const
        (fun _ => Or.inr hq.le))
  have h₀ : Tendsto (fun n => B (y n - z)) atTop (𝓝 0) := by
    have h : Tendsto (fun n => y n - z) atTop (𝓝 (z - z)) := ht.sub tendsto_const_nhds
    simpa only [sub_self, B, show (0 : D.Jet (Point d)).fst = 0 from rfl,
      Function.comp_def, norm_zero, Real.zero_rpow hp.ne',
      mul_zero, zero_mul] using (hB.tendsto _).comp h
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) h₀
  have hc : y n - z ∈ closure (D.compactJets (Point d)) :=
    (D.compactJetSpace (Point d)).topologicalClosure.sub_mem (subset_closure (hy n)) hz
  have hco : ⇑(b n - v) =ᵐ[D.bulk] ⇑(y n - z).fst :=
    (Lp.coeFn_sub _ _).trans (((hb n).sub hv).trans (Lp.coeFn_sub _ _).symm)
  rw [Lp.norm_def, eLpNorm_congr_ae hco]
  have hC := interpolationConst_nonneg d
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (D.eLpNorm_four_closure hd hc)).trans_eq (ENNReal.toReal_ofReal (by positivity))

theorem mixedTrilinear_tendsto (a : D.VelocityFour)
    {g : ℕ → D.Derivs (Point d)} {G : D.Derivs (Point d)} (hg : Tendsto g atTop (𝓝 G))
    {b : ℕ → D.VelocityFour} {B : D.VelocityFour} (hb : Tendsto b atTop (𝓝 B)) :
    Tendsto (fun n => D.mixedTrilinear a (g n) (b n)) atTop (𝓝 (D.mixedTrilinear a G B)) := by
  have hc : Continuous (fun x : D.Derivs (Point d) × D.VelocityFour =>
      D.mixedTrilinear a x.1 x.2) :=
    ((D.mixedTrilinear a).continuous.comp continuous_fst).clm_apply continuous_snd
  exact (hc.tendsto _).comp (hg.prodMk_nhds hb)

variable (hd : d = 2 ∨ d = 3)

include hd in
theorem mixedTrilinear_skew {u : D.Velocity} (hu : D.DivFree u)
    {a b c : D.VelocityFour} (ha : ⇑a =ᵐ[D.bulk] ⇑u)
    {v w : D.Jet (Point d)} (hv : v ∈ closure (D.compactJets (Point d)))
    (hw : w ∈ closure (D.compactJets (Point d)))
    (hb : ⇑b =ᵐ[D.bulk] ⇑v.fst) (hc : ⇑c =ᵐ[D.bulk] ⇑w.fst) :
    D.mixedTrilinear a v.snd c = -D.mixedTrilinear a w.snd b := by
  obtain ⟨y, B, hy, hB, ty, tB⟩ := D.compactJets_four_approx hd hv hb
  obtain ⟨z, C, hz, hC, tz, tC⟩ := D.compactJets_four_approx hd hw hc
  apply tendsto_nhds_unique (D.mixedTrilinear_tendsto a ty tC)
  exact (D.mixedTrilinear_tendsto a tz tB).neg.congr' (Eventually.of_forall fun n =>
    (D.mixedTrilinear_skew_compact hu ha (hy n) (hz n) (hB n) (hC n)).symm)

/-- Only the last two velocities must vanish on the boundary. -/
theorem trilinear_skew_divFree {u : D.Velocity} (hu : D.DivFree u)
    {a : D.VelocityFour} (ha : ⇑a =ᵐ[D.bulk] ⇑u) (v w : D.VGraph) :
    D.mixedTrilinear a v.val.snd (D.VEmbedFour hd w) =
      -D.mixedTrilinear a w.val.snd (D.VEmbedFour hd v) :=
  D.mixedTrilinear_skew hd hu ha (v := v.val) (w := w.val) v.property.1.2 w.property.1.2
    (D.VEmbedFour_ae hd v) (D.VEmbedFour_ae hd w)

theorem trilinear_skew (u v w : D.VGraph) :
    D.trilinear hd u v w = -D.trilinear hd u w v :=
  D.trilinear_skew_divFree hd (D.divFree_of_mem_H (D.VEmbed_mem u).1)
    (D.VEmbedFour_ae hd u) v w

theorem trilinear_diag (u v : D.VGraph) : D.trilinear hd u v v = 0 := by
  linarith only [D.trilinear_skew hd u v v]

end NavierStokes.Domain
