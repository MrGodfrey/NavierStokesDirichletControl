module

public import NavierStokes.Remainder.SlowLower
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The bracket paired with the Stokes load -/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
noncomputable section

namespace NavierStokes.Domain

variable {d : ℕ} {D : Domain d} {A W : Point d → Point d} {v z : D.VGraph}
  {u p q : D.Velocity} {M : ℝ}

theorem stretch_norm (h : D.spatialBound 2 A M)
    (hu : ⇑u =ᵐ[D.bulk] W) (hp : ⇑p =ᵐ[D.bulk] fun x => fderiv ℝ A x (W x)) :
    ‖p‖ ≤ M * ‖u‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [hu,hp,ae_restrict_mem D.isOpen.measurableSet] with x hx he hm
  rw [hx,he]
  exact ((fderiv ℝ A x).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (h.derivative hm) (norm_nonneg _))

variable [NeZero d]

theorem tangent_transport_zero (ha : D.SmoothSolenoidal A)
    (ht : ∀ x ∈ frontier D.carrier, ⟪D.normal x,A x⟫ = 0) (hW : ContDiff ℝ ∞ W)
    (hu : ⇑u =ᵐ[D.bulk] W) (hp : ⇑p =ᵐ[D.bulk] fun x => fderiv ℝ W x (A x)) :
    ⟪p,u⟫ = 0 := by
  have hc : ContDiff ℝ ∞ (kinetic W) :=
    contDiff_const.mul (hW.inner ℝ hW)
  have he := ha.transport hc.contDiffOn
  have hz : (∫ x, kinetic W x * ⟪D.normal x,A x⟫ ∂D.surface) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [D.ae_boundary] with x hx
    rw [ht _ hx,mul_zero,Pi.zero_apply]
  rw [hz] at he
  have hi := (mul_eq_zero.mp he.symm).resolve_left (NNReal.coe_ne_zero.mpr
    (Area.surfaceScale_pos d).ne')
  rw [L2.inner_def]
  refine Eq.trans (integral_congr_ae ?_) hi
  filter_upwards [hu,hp] with x hx he'
  rw [hx,he',← inner_gradient_left,kinetic_gradient (hW.differentiable (by simp) x),
    ContinuousLinearMap.adjoint_inner_left,real_inner_comm]

theorem lie_mass_bound (hA : ContDiff ℝ ∞ A) (ha : D.SmoothSolenoidal A)
    (ht : ∀ x ∈ frontier D.carrier, ⟪D.normal x,A x⟫ = 0)
    (h : D.spatialBound 2 A M) (hv : D.Represents v.val W)
    (hz : D.Represents z.val (lieVelocity A W)) :
    |⟪D.VEmbed z,D.VEmbed v⟫| ≤ M*‖D.VEmbed v‖^2 := by
  let r (x : Point d) := fderiv ℝ A x (W x)
  have hr : Continuous r := (hA.continuous_fderiv (by simp)).clm_apply hv.1.continuous
  let p := (D.continuous_mem_bulk hr).toLp _
  have hp : ⇑p =ᵐ[D.bulk] r := (D.continuous_mem_bulk hr).coeFn_toLp
  have he : ⇑(D.VEmbed z + p) =ᵐ[D.bulk] fun x => fderiv ℝ W x (A x) := by
    filter_upwards [hz.2.1,hp,Lp.coeFn_add (D.VEmbed z) p] with x hx hy he
    rw [he,Pi.add_apply,VEmbed_apply,hx,hy]
    exact sub_add_cancel _ _
  have h₁ := tangent_transport_zero ha ht hv.1 (u := D.VEmbed v) hv.2.1 he
  rw [inner_add_left] at h₁
  rw [eq_neg_of_add_eq_zero_left h₁,abs_neg,sq,← mul_assoc]
  exact (abs_real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right (stretch_norm h hv.2.1 hp) (norm_nonneg _))

theorem lie_column_bound (hA : ContDiff ℝ ∞ A) (ha : D.SmoothSolenoidal A)
    (ht : ∀ x ∈ frontier D.carrier, ⟪D.normal x,A x⟫ = 0)
    (h : D.spatialBound 2 A M) (hM : 0 ≤ M)
    (hv : D.Represents v.val W) (hz : D.Represents z.val (lieVelocity A W)) (i : Fin d) :
    |⟪z.val.snd i,v.val.snd i⟫| ≤ M*(d+2:ℝ)*‖v‖^2 := by
  let Y (x : Point d) := fderiv ℝ W x (axis i)
  have hy : ContDiff ℝ ∞ Y := (hv.1.fderiv_right (by simp)).clm_apply contDiff_const
  let r (x : Point d) := fderiv ℝ Y x (A x)
  have hr : Continuous r := (hy.continuous_fderiv (by simp)).clm_apply hA.continuous
  let p := (D.continuous_mem_bulk hr).toLp _
  have hp : ⇑p =ᵐ[D.bulk] r := (D.continuous_mem_bulk hr).coeFn_toLp
  have he : ⇑(z.val.snd i - p) =ᵐ[D.bulk] lieLower A W i := by
    filter_upwards [hz.2.2 i,hp,Lp.coeFn_sub (z.val.snd i) p] with x hx hy he
    rw [he,Pi.sub_apply,hx,hy,lieVelocity_column hA hv.1]
    exact add_sub_cancel_left _ _
  have h₁ := tangent_transport_zero ha ht hy (hv.2.2 i) hp
  have h₂ := abs_real_inner_le_norm (z.val.snd i - p) (v.val.snd i)
  rw [inner_sub_left,h₁,sub_zero] at h₂
  refine h₂.trans ?_
  rw [sq,← mul_assoc, mul_assoc M (d+2:ℝ)]
  exact mul_le_mul (lieLower_bound h hA hM hv i he) (gradient_column_le v i)
    (norm_nonneg _) (by positivity)

theorem lie_pair_bound (hA : ContDiff ℝ ∞ A) (ha : D.SmoothSolenoidal A)
    (ht : ∀ x ∈ frontier D.carrier, ⟪D.normal x,A x⟫ = 0)
    (h : D.spatialBound 2 A M) (hM : 0 ≤ M)
    (hv : D.Represents v.val W) (hz : D.Represents z.val (lieVelocity A W))
    (hq : D.VAdjoint q = v) :
    |⟪D.VEmbed z,q⟫| ≤ (1+d*(d+2):ℝ)*M*‖v‖^2 := by
  have he : ⟪D.VEmbed z,q⟫ = ⟪z,v⟫ := by
    rw [← hq,VAdjoint,ContinuousLinearMap.adjoint_inner_right]
  rw [he,D.VGraph_inner,PiLp.inner_apply]
  refine (abs_add_le _ _).trans ?_
  have hm := (lie_mass_bound hA ha ht h hv hz).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (D.VEmbed_norm_le v) 2) hM)
  have hd := (Finset.abs_sum_le_sum_abs _ Finset.univ).trans
    (Finset.sum_le_sum fun i _ => lie_column_bound hA ha ht h hM hv hz i)
  refine (add_le_add hm hd).trans ?_
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact le_of_eq (by ring)

end NavierStokes.Domain
