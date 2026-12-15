module

public import NavierStokes.Observability.BoundaryForm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp

/-!
# Integrated pressure flux for arbitrary wall traces

The divergence-free correction makes no contribution to the spatial
integral. The remaining error is the square of a wall operator of
order two, with an explicit decaying coefficient.
-/

@[expose] public section

open Set MeasureTheory Filter InnerProductSpace
open scoped ContDiff Topology RealInnerProductSpace

noncomputable section

namespace NavierStokes.Observability.Heat

variable {d : ℕ} {D : Domain d}

variable {W : Set (Point d)} {F : D.SpatialWeight W} {p η : Point d → ℝ}
    {δ L r M : ℝ}

/-- Coefficient multiplying the rotated field in the flux correction. -/
def correctionScale (L r : ℝ) :=
  2 * (r * normalScale L) * Real.exp (-A L r 0)^2

/-- Coefficient in the lower bound for the flux before division by r. -/
def wallScale (L r M : ℝ) := M^5/r * Real.exp (-2 * A L r 0)

namespace SpatialBounds

variable {B : SpatialBounds F}

theorem WallJet.flux_lower (H : B.WallJet L M) (hL : 8 ≤ L)
    (hr : 2*M^3 ≤ r) (hp : ContDiff ℝ ∞ p) {x : Point d} (hx : x ∈ frontier D.carrier) :
    -(wallScale L r M * ‖wallRemainder F.f p x‖^2) ≤
      ⟪D.normal x,frozenFlux F.f B.δ L r p x⟫ -
      correctionScale L r * ⟪D.normal x,wallRotation F.f p x⟫ := by
  obtain ⟨c,hc,hg,hh,hJ⟩ := H.atWall x hx
  have hM := zero_lt_one.trans_le H.large
  have hr₀ : 0 < r := lt_of_lt_of_le (by positivity) hr
  have hK := normalScale_large hL
  have hn := D.normal_unit hx
  let h := shifted F.f B.δ L 1 2 1
  have h₁ : r/M ≤ r * normalScale L * c := by
    rw [← mul_one_div]
    exact mul_le_mul (le_mul_of_one_le_right hr₀.le hK) hc
      (by positivity) (mul_nonneg hr₀.le (zero_le_one.trans hK))
  have h₂ : |shifted F.f B.δ L r 2 1 x| ≤ M*r := by
    rw [shift_linear,abs_mul,abs_of_pos hr₀,mul_comm M]
    exact mul_le_mul_of_nonneg_left hh hr₀.le
  have h₃ : -(M*r) ≤ fderiv ℝ (shifted F.f B.δ L r 2 1) x (D.normal x) := by
    apply (abs_le.mp ?_).1
    have hd := ((shifted_regular F.smooth B.δ L 1 2).slice midpoint).differentiable (by simp) x
    rw [shift_linear,fderiv_const_mul hd,smul_apply,smul_eq_mul,abs_mul,
      abs_of_pos hr₀,mul_comm M]
    apply mul_le_mul_of_nonneg_left _ hr₀.le
    have he := (fderiv ℝ h x).le_opNorm (D.normal x)
    rw [hn,mul_one,Real.norm_eq_abs] at he
    exact he.trans hJ
  have h₄ : |r * normalScale L| ≤ M*r := by
    rw [abs_of_nonneg (mul_nonneg hr₀.le (zero_le_one.trans hK)),mul_comm M]
    exact mul_le_mul_of_nonneg_left H.scale hr₀.le
  unfold correctionScale
  rw [corrected_flux F.smooth hp B.δ L r hn (F.wall _ hx) hg]
  refine le_trans ?_ (wallQuad_lower H.large hr h₁ h₂ h₃ h₄ _ _ _)
  have he := abs_real_inner_le_norm (D.normal x) (wallRemainder F.f p x)
  rw [hn,one_mul] at he
  rw [wallScale,mul_pow,sq (Real.exp _),← Real.exp_add,
    show -A L r 0 + -A L r 0 = -2 * A L r 0 by ring,← mul_assoc,neg_le_neg_iff,
    ← sq_abs ⟪D.normal x,wallRemainder F.f p x⟫]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) he 2) (by positivity)

end SpatialBounds

theorem integrable_wall [NeZero d] (D : Domain d) {f : Point d → ℝ} (hf : Continuous f) :
    Integrable f D.surface := by
  obtain ⟨C,hC⟩ := D.compact_closure.exists_bound_of_continuousOn hf.continuousOn
  exact Integrable.of_bound hf.aestronglyMeasurable C
    (D.ae_boundary.mono fun x hx => hC x (frontier_subset_closure hx))

theorem integrable_normal [NeZero d] (D : Domain d) {f : Point d → Point d} (hf : Continuous f) :
    Integrable (fun x => ⟪D.normal x,f x⟫) D.surface := by
  have he := integrable_wall D (D.normalExtension_smooth.continuous.inner hf)
  exact he.congr (D.ae_boundary.mono fun x hx => by simp only [D.normalExtension_eq hx])

/-- Wall contribution in the normalization of bulk volume. -/
def wallError (D : Domain d) (η : Point d → ℝ) (p : Point d → ℝ) :=
  (∫ x, ‖wallRemainder η p x‖^2 ∂D.surface) / (Area.surfaceScale d : ℝ)

namespace SpatialBounds

variable {B : SpatialBounds F}

theorem WallJet.flux_integral [NeZero d] (H : B.WallJet L M) (hL : 8 ≤ L)
    (hr : 2*M^3 ≤ r) (hp : ContDiff ℝ ∞ p) :
    -(wallScale L r M * wallError D F.f p) ≤
      ∫ x, div (frozenFlux F.f B.δ L r p) x ∂D.bulk := by
  have hf := frozenFlux_smooth F.smooth hp B.δ L r
  have hg := wallRotation_smooth F.smooth hp
  have ho := wallRemainder_smooth F.smooth hp
  have hs : (0 : ℝ) < Area.surfaceScale d := NNReal.coe_pos.mpr (Area.surfaceScale_pos d)
  have h₀ : (∫ x, ⟪D.normal x,wallRotation F.f p x⟫ ∂D.surface) = 0 := by
    rw [← div_integral D hg]
    simp only [wallRotation_div F.smooth hp,integral_zero,mul_zero]
  have h₁ := integrable_normal D hf.continuous
  have h₂ := integrable_normal D hg.continuous
  have h₃ := integrable_wall D (ho.continuous.norm.pow 2)
  have he := integral_mono_ae ((h₃.const_mul (wallScale L r M)).neg)
    (h₁.sub (h₂.const_mul (correctionScale L r))) (D.ae_boundary.mono fun _ hx =>
      H.flux_lower hL hr hp hx)
  simp only [Pi.neg_apply,Pi.sub_apply,Pi.pow_apply] at he
  rw [integral_neg,integral_const_mul,integral_sub h₁ (h₂.const_mul _),
    integral_const_mul,h₀,mul_zero,sub_zero,← div_integral D hf] at he
  rw [wallError,← mul_div_assoc,← neg_div,div_le_iff₀ hs,mul_comm _ (Area.surfaceScale d : ℝ)]
  exact he

end SpatialBounds

end NavierStokes.Observability.Heat
