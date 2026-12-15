module

public import NavierStokes.Remainder.Strain
public import NavierStokes.Remainder.SlowPair
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Transport cancellation and the Hardy estimate for the residual matrix -/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ContDiff RealInnerProductSpace
noncomputable section

namespace NavierStokes.Remainder

open Domain Strong Linear

variable {d : ℕ} {D : Domain d} {G : Background d} {a b s t δ C H M : ℝ}
    {v : D.VGraph} {W : Point d → Point d} {hd : d = 2 ∨ d = 3}
    {N : D.VGraph →L[ℝ] D.Velocity →L[ℝ] D.Velocity}


variable {κ : ℝ}

theorem transport_wall_zero [NeZero d] (ha : D.SmoothSolenoidal (G.slice t))
    (hW : ContDiff ℝ ∞ W) (hs : tsupport W ⊆ D.carrier)
    {u p : D.Velocity}
    (hu : ⇑u =ᵐ[D.bulk] W) (hp : ⇑p =ᵐ[D.bulk] fun x => fderiv ℝ W x (G.slice t x)) :
    ⟪p,u⟫ = 0 := by
  have hc : ContDiff ℝ ∞ (kinetic W) :=
    contDiff_const.mul (hW.inner ℝ hW)
  have he := ha.transport hc.contDiffOn
  have hz : (∫ x, kinetic W x * ⟪D.normal x,G.slice t x⟫ ∂D.surface) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [D.ae_boundary] with x hx
    have ho : x ∉ D.carrier := by rw [← D.isOpen.interior_eq]; exact hx.2
    have hw : W x = 0 := image_eq_zero_of_notMem_tsupport fun h => ho (hs h)
    simp [kinetic,hw]
  rw [hz] at he
  have hi := (mul_eq_zero.mp he.symm).resolve_left (NNReal.coe_ne_zero.mpr
    (Area.surfaceScale_pos d).ne')
  rw [L2.inner_def]
  refine Eq.trans (integral_congr_ae ?_) hi
  filter_upwards [hu,hp] with x hx he'
  rw [hx,he',← inner_gradient_left,kinetic_gradient (hW.differentiable (by simp) x),
    ContinuousLinearMap.adjoint_inner_left,real_inner_comm]

private theorem point_work {r ρ : ℝ} (w z : Point d) (X A : SpatialEnd d)
    (hρ : ‖w‖ = ρ*r) (hb : ρ^2 * ‖X - δ⁻¹ • A‖ ≤ M*ρ^2+κ) :
    ⟪w - z - X w,w⟫ + ⟪z,w⟫ + δ⁻¹ * ⟪A w,w⟫ ≤
      (1+M) * ‖w‖^2 + κ * ‖r‖^2 := by
  let T := X - δ⁻¹ • A
  have he : -⟪T w,w⟫ ≤ ‖T‖ * ‖w‖^2 := by
    rw [sq,← mul_assoc]
    exact (neg_le_abs _).trans ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (T.le_opNorm w) (norm_nonneg _)))
  have ht : ‖T‖ * ‖w‖^2 ≤ M*‖w‖^2 + κ*‖r‖^2 := by
    rw [Real.norm_eq_abs,sq_abs,hρ,mul_pow]
    unfold T
    linarith only [mul_le_mul_of_nonneg_right hb (sq_nonneg r)]
  have hh := he.trans ht
  simp only [T,sub_apply,smul_apply,
    inner_sub_left,real_inner_smul_left] at hh
  rw [inner_sub_left,inner_sub_left,real_inner_self_eq_norm_sq]
  linarith only [hh]

private theorem integrable_sq {E : Type} [NormedAddCommGroup E] (v : D.Bulk E) :
    Integrable (fun x => ‖v x‖^2) D.bulk :=
  (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable v)).mp (Lp.memLp _)

theorem residual_work {u p q k : D.Velocity} {r : D.Bulk ℝ}
    {X A : Point d → SpatialEnd d}
    (hp : ⇑p =ᵐ[D.bulk] fun x => u x - k x - X x (u x))
    (hq : ⇑q =ᵐ[D.bulk] fun x => A x (u x))
    (hr : ∀ᵐ x ∂D.bulk, 0 ≤ r x ∧ ‖u x‖ = D.wallDist x * r x)
    (hb : ∀ x ∈ D.carrier, D.wallDist x^2 * ‖X x - δ⁻¹ • A x‖ ≤ M*D.wallDist x^2+κ) :
    ⟪p,u⟫ + ⟪k,u⟫ + δ⁻¹ * ⟪q,u⟫ ≤ (1+M) * ‖u‖^2 + κ * ‖r‖^2 := by
  have hi := L2.integrable_inner (𝕜 := ℝ) p u
  have hj := L2.integrable_inner (𝕜 := ℝ) k u
  have hij : Integrable (fun x => ⟪p x,u x⟫ + ⟪k x,u x⟫) D.bulk := hi.add hj
  have hl := (L2.integrable_inner (𝕜 := ℝ) q u).const_mul δ⁻¹
  have hu := (integrable_sq u).const_mul (1+M)
  have hv := (integrable_sq r).const_mul κ
  rw [L2.inner_def,L2.inner_def,L2.inner_def,l2_norm_sq,l2_norm_sq,
    ← integral_const_mul,← integral_const_mul,← integral_const_mul,
    ← integral_add hi hj,← integral_add hij hl,← integral_add hu hv]
  apply integral_mono_ae (hij.add hl) (hu.add hv)
  filter_upwards [hp,hq,hr,ae_restrict_mem D.isOpen.measurableSet] with x h₁ h₂ h₃ hx
  change ⟪p x,u x⟫ + ⟪k x,u x⟫ + δ⁻¹ * ⟪q x,u x⟫ ≤ (1+M) * ‖u x‖^2 + κ * ‖r x‖^2
  rw [h₁,h₂]
  exact point_work _ _ _ _ h₃.2 (hb x hx)

end NavierStokes.Remainder
