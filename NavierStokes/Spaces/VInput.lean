module

public import NavierStokes.Spaces.VInverse
import Mathlib.Tactic.Positivity

/-!
# Strong continuity of the matrix-weighted inputs to spatial smoothing

Smooth dependence near the undeformed closure gives uniform control of the
coefficient and its spatial derivative. Only the fixed input jet needs L² regularity.
-/

@[expose] public section

open Set MeasureTheory Filter Metric
open scoped ContDiff RealInnerProductSpace Pointwise Topology

noncomputable section

namespace NavierStokes.Domain

variable {d : ℕ} {D : Domain d}

variable (D) {A : Point d → SpatialEnd d}

def matrixApply (h : Continuous A) (u : D.Velocity) : D.Velocity :=
  (D.matrix_memLp h u).toLp _

theorem matrixApply_ae (h : Continuous A) (u : D.Velocity) :
    ⇑(D.matrixApply h u) =ᵐ[D.bulk] (fun x => A x (u x)) :=
  (D.matrix_memLp h u).coeFn_toLp

theorem matrixApply_tendsto {M : ℝ → Point d → SpatialEnd d}
    (hc : ∀ x, ContinuousAt M.uncurry (0,x)) (h₀ : Continuous (M 0))
    {δ : ℕ → ℝ} (hd : Tendsto δ atTop (𝓝 0)) (h : ∀ n, Continuous (M (δ n)))
    (u : D.Velocity) :
    Tendsto (fun n => D.matrixApply (h n) u) atTop (𝓝 (D.matrixApply h₀ u)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let r := ε / (‖u‖ + 1)
  have hr : 0 < r := div_pos hε (by positivity)
  have hb : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ x ∈ closure D.carrier, ‖M s x - M 0 x‖ < r := by
    apply D.compact_closure.eventually_forall_of_forall_eventually
      (P := fun s x => ‖M s x - M 0 x‖ < r)
    intro x _
    have he : ContinuousAt (fun p : ℝ × Point d => ‖M p.1 p.2 - M 0 p.2‖) (0,x) :=
      ((hc x).sub (h₀.continuousAt.comp continuousAt_snd)).norm
    exact he.eventually (gt_mem_nhds (by simpa using hr))
  filter_upwards [hd.eventually hb] with n hn
  rw [dist_eq_norm]
  have hlt : r * ‖u‖ < ε := by
    apply (mul_lt_mul_of_pos_left (lt_add_one ‖u‖) hr).trans_eq
    exact div_mul_cancel₀ _ (by positivity)
  refine lt_of_le_of_lt (Lp.norm_le_mul_norm_of_ae_le_mul ?_) hlt
  filter_upwards [Lp.coeFn_sub (D.matrixApply (h n) u) (D.matrixApply h₀ u),
    D.matrixApply_ae (h n) u,D.matrixApply_ae h₀ u,ae_restrict_mem D.isOpen.measurableSet]
    with x hx ha hb hxD
  rw [hx,Pi.sub_apply,ha,hb]
  exact ((M (δ n) x - M 0 x).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (hn x (subset_closure hxD)).le (norm_nonneg _))

namespace InwardFlow

variable {D} (F : D.InwardFlow) (z : D.Jet (Point d)) (j : Fin d)

def derivativeInput {δ : ℝ} (hr : F.regular δ) : D.Velocity :=
  ∑ i, (D.matrixApply (F.coeff_smooth j i hr).continuous (z.snd i) +
    D.matrixApply (F.coeffDeriv_continuous j i hr) z.fst)

theorem derivativeInput_ae {δ : ℝ} (hr : F.regular δ) :
    ⇑(F.derivativeInput z j hr) =ᵐ[D.bulk] (fun x =>
      ∑ i, (F.coeff j i δ x (z.snd i x) + F.coeffDeriv j i δ x (z.fst x))) := by
  let f := fun i => D.matrixApply (F.coeff_smooth j i hr).continuous (z.snd i) +
    D.matrixApply (F.coeffDeriv_continuous j i hr) z.fst
  have he (i) : ⇑(f i) =ᵐ[D.bulk] (fun x =>
      F.coeff j i δ x (z.snd i x) + F.coeffDeriv j i δ x (z.fst x)) :=
    (Lp.coeFn_add _ _).trans ((D.matrixApply_ae _ _).add (D.matrixApply_ae _ _))
  refine (Lp.coeFn_finsetSum Finset.univ f).trans ?_
  filter_upwards [eventually_all.mpr he] with x hx
  rw [Finset.sum_apply]
  exact Finset.sum_congr rfl fun i _ => hx i

theorem derivativeInput_zero : F.derivativeInput z j F.regular_zero = z.snd j := by
  apply Lp.ext
  refine (F.derivativeInput_ae z j F.regular_zero).trans ?_
  filter_upwards with x
  simp only [coeff_zero,coeffDeriv_zero,smul_apply,ContinuousLinearMap.id_apply,zero_apply,add_zero]
  simp [axis,PiLp.single_apply]

theorem derivativeInput_tendsto {δ : ℕ → ℝ} (hd : Tendsto δ atTop (𝓝 0))
    (hr : ∀ n, F.regular (δ n)) :
    Tendsto (fun n => F.derivativeInput z j (hr n)) atTop (𝓝 (z.snd j)) := by
  suffices ht : Tendsto (fun n => F.derivativeInput z j (hr n)) atTop
      (𝓝 (F.derivativeInput z j F.regular_zero)) by
    rwa [F.derivativeInput_zero] at ht
  unfold derivativeInput
  apply tendsto_finsetSum
  intro i _
  exact (D.matrixApply_tendsto (M := F.coeff j i)
    (fun x => (F.coeff_at j i F.regular_zero x).continuousAt)
    (F.coeff_smooth j i F.regular_zero).continuous hd
    (fun n => (F.coeff_smooth j i (hr n)).continuous) (z.snd i)).add
    (D.matrixApply_tendsto (M := F.coeffDeriv j i)
      (fun x => (F.coeffDeriv_at j i F.regular_zero x).continuousAt)
      (F.coeffDeriv_continuous j i F.regular_zero) hd
      (fun n => F.coeffDeriv_continuous j i (hr n)) z.fst)

end InwardFlow

end NavierStokes.Domain
