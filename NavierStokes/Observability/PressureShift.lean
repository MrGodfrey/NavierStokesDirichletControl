module

public import NavierStokes.Observability.PressureRemainder
public import NavierStokes.Potential.Poincare
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FunProp

/-!
# Local normalization of pressure on an interior observation domain

An arbitrary nonempty open observation set contains a smooth domain
with compact closure in that set. Subtracting a spatial constant only
on each frozen time slice lets us use the mean-zero Poincaré inequality.
-/

@[expose] public section

open Set MeasureTheory Filter InnerProductSpace
open scoped ContDiff Topology RealInnerProductSpace

noncomputable section

namespace NavierStokes.Observability.Heat

variable {d : ℕ} {D : Domain d}

open Domain Metric

variable {W : Set (Point d)} {p : Point d → ℝ}

theorem observation_domain (hW : D.IsInteriorControl W) :
    ∃ O : Domain d, closure O.carrier ⊆ W ∧ D.IsInteriorControl O.carrier := by
  obtain ⟨⟨c,hc⟩,ho,hs⟩ := hW
  obtain ⟨r,hr,h⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds hc)
  let ρ := fun x : Point d => ‖x-c‖^2 - r^2
  have hρ : ContDiff ℝ ∞ ρ :=
    (((contDiff_id.sub contDiff_const).norm_sq ℝ).sub contDiff_const)
  have hρ' (x : Point d) : gradient ρ x = (2 : ℝ) • (x-c) := by
    apply HasGradientAt.gradient
    rw [hasGradientAt_iff_hasFDerivAt]
    have hd := (hasStrictFDerivAt_norm_sq (x-c)).hasFDerivAt.comp x
      ((hasFDerivAt_id x (𝕜 := ℝ)).sub_const c)
    convert! hd.sub_const (r^2) using 1
    ext y
    simp [two_smul]
  have hO : ∃ O : Domain d, O.carrier = ball c r := by
    refine ⟨⟨ball c r,isOpen_ball,
      (convex_ball _ _).isConnected ⟨c,mem_ball_self hr⟩,isBounded_ball,
      fun y => ‖gradient ρ y‖⁻¹ • gradient ρ y,?_⟩,rfl⟩
    intro x _
    refine ⟨univ,ρ,isOpen_univ,mem_univ _,hρ.contDiffOn,?_,?_⟩
    · intro y _
      rw [mem_ball,dist_eq_norm]
      unfold ρ
      rw [sub_neg,sq_lt_sq₀ (norm_nonneg _) hr.le]
    · intro y hy
      have he := (show y ∈ sphere c r by rw [← frontier_ball c hr.ne']; exact hy.2)
      rw [mem_sphere,dist_eq_norm] at he
      refine ⟨by simp [ρ,he],?_,rfl⟩
      rw [hρ']
      exact smul_ne_zero two_ne_zero (norm_ne_zero_iff.mp (he.symm ▸ hr.ne'))
  obtain ⟨O,hO⟩ := hO
  refine ⟨O,?_,?_⟩
  · rw [hO,closure_ball c hr.ne']
    exact h
  rw [hO]
  exact ⟨⟨c,mem_ball_self hr⟩,isOpen_ball,(ball_subset_closedBall.trans h).trans hs⟩

theorem smooth_gradient_sq {v : D.ScalarH1} (hp : D.Represents v.val p) :
    ‖v.val.snd‖^2 = ∫ x, ‖gradient p x‖^2 ∂D.bulk := by
  have hi (i) : Integrable (fun x => ‖v.val.snd i x‖^2) D.bulk :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable _)).mp (Lp.memLp _)
  rw [PiLp.norm_sq_eq_of_L2]
  simp_rw [l2_norm_sq]
  rw [← integral_finsetSum _ (fun i _ => hi i)]
  refine integral_congr_ae ?_
  filter_upwards [ae_all_iff.mpr hp.2.2] with x hx
  rw [← grad_sum_sq]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hx i,Real.norm_eq_abs,sq_abs]
  rfl

theorem smooth_poincare [NeZero d] (D : Domain d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p : Point d → ℝ, ContDiff ℝ ∞ p →
      (∫ x, p x ∂D.bulk) = 0 →
      (∫ x, p x ^ 2 ∂D.bulk) ≤ C * (∫ x, ‖gradient p x‖^2 ∂D.bulk) := by
  obtain ⟨c,hc,h⟩ := D.meanZero_poincare
  refine ⟨(c^2)⁻¹,by positivity,?_⟩
  intro p hp he
  obtain ⟨v,hv⟩ := D.exists_smooth_scalar hp
  have hm : D.scalarMass v.val.fst = 0 := by
    rw [scalarMass_eq,integral_congr_ae hv.2.1,he]
  have hv₀ : ‖v.val.fst‖^2 ≤ ‖v‖^2 := by
    change _ ≤ ‖v.val‖^2
    rw [WithLp.prod_norm_sq_eq_of_L2]
    exact le_add_of_nonneg_right (sq_nonneg _)
  have he' : (∫ x, p x ^ 2 ∂D.bulk) = ‖v.val.fst‖^2 := by
    rw [l2_norm_sq]
    apply integral_congr_ae
    filter_upwards [hv.2.1] with x hx
    rw [hx,Real.norm_eq_abs,sq_abs]
  rw [he',← smooth_gradient_sq hv,le_inv_mul_iff₀ (sq_pos_of_pos hc)]
  refine le_trans (mul_le_mul_of_nonneg_left hv₀ (sq_nonneg _)) ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ (by positivity) (h v hm) 2

theorem gradient_shift (hp : ContDiff ℝ ∞ p) (c : ℝ) :
    gradient (fun x => p x - c) = gradient p := by
  funext x
  rw [gradient,gradient,fderiv_fun_sub (hp.differentiable (by simp) x)
    (differentiableAt_const _),fderiv_fun_const,Pi.zero_apply,sub_zero]

theorem pressure_shift [NeZero d] (D : Domain d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p : Point d → ℝ, ContDiff ℝ ∞ p →
      ∃ c : ℝ, (∫ x, (p x - c)^2 ∂D.bulk) ≤ C * (∫ x, ‖gradient p x‖^2 ∂D.bulk) := by
  obtain ⟨C,hC,h⟩ := smooth_poincare D
  refine ⟨C,hC,?_⟩
  intro p hp
  let c := (∫ x, p x ∂D.bulk) / volume.real D.carrier
  have he : (∫ x, p x - c ∂D.bulk) = 0 := by
    rw [integral_sub (integrable_bulk D hp.continuous) (integrable_const _)]
    change (∫ x, p x ∂D.bulk) - (∫ _ in D.carrier, c) = 0
    rw [setIntegral_const,smul_eq_mul,mul_div_cancel₀ _ D.volume_real_pos.ne',sub_self]
  exact ⟨c,by simpa only [gradient_shift hp] using h (fun x => p x - c) (hp.sub contDiff_const) he⟩

end NavierStokes.Observability.Heat
