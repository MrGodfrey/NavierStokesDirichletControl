module

public import NavierStokes.Energy.PhysicalSequence
public import NavierStokes.Spaces.ConvectionDual
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Time derivative estimates uniform in the Galerkin stage

On every mass ball and for every positive `ε`, the dual norm of the drift
is bounded by a constant plus `ε` times the squared graph and source norms.
This form avoids the endpoint of Hölder's inequality in time.
-/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace

namespace NavierStokes.Energy.Galerkin

theorem sublinear_power {θ c ε : ℝ} (hθ : 0 ≤ θ) (ht : θ < 1) (hc : 0 ≤ c) (hε : 0 < ε) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x : ℝ, 0 ≤ x → c * x ^ θ ≤ K + ε * x := by
  have h0 := (tendsto_rpow_neg_atTop (sub_pos.mpr ht)).const_mul c
  rw [mul_zero] at h0
  obtain ⟨R, hR⟩ := eventually_atTop.mp
    ((h0.eventually (gt_mem_nhds hε)).and (eventually_gt_atTop (0 : ℝ)))
  have hR0 := (hR R le_rfl).2
  refine ⟨c * R ^ θ, by positivity, fun x hx => ?_⟩
  rcases le_total x R with h | h
  · exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx h hθ) hc).trans
      (le_add_of_nonneg_right (mul_nonneg hε.le hx))
  · have hpos := (hR x h).2
    have he : x ^ θ = x ^ (-(1 - θ)) * x := by
      rw [← Real.rpow_add_one hpos.ne', show -(1 - θ) + 1 = θ by ring]
    rw [he, ← mul_assoc]
    exact (mul_le_mul_of_nonneg_right (hR x h).1.le hx).trans
      (le_add_of_nonneg_left (by positivity))

theorem linear_absorb {ε : ℝ} (hε : 0 < ε) (c x : ℝ) :
    c * x ≤ c ^ 2 / (4 * ε) + ε * x ^ 2 := by
  rw [← sub_le_iff_le_add, le_div_iff₀ (by positivity : 0 < 4 * ε)]
  nlinarith only [sq_nonneg (c - 2 * ε * x)]

end NavierStokes.Energy.Galerkin

namespace NavierStokes.Domain

open Energy.Galerkin

variable {d : ℕ} (D : Domain d) (hd : d = 2 ∨ d = 3)

include hd in
private theorem convection_scalar {M ε : ℝ} (hM : 0 ≤ M) (hε : 0 < ε) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (B m g r p : ℝ), 0 ≤ m → m ≤ M → 0 ≤ g → g ≤ r → 0 ≤ p →
      p ≤ interpolationConst d * m ^ (1 - (d : ℝ) / 4) * g ^ ((d : ℝ) / 4) →
      B ≤ (d : ℝ) * p * p → B ≤ K + ε * r ^ 2 := by
  let θ := (d : ℝ) / 4
  have ht : θ < 1 := by unfold θ; rcases hd with h | h <;> norm_num [h]
  have hθ : 0 ≤ θ := by unfold θ; positivity
  let c := interpolationConst d * M ^ (1 - θ)
  have hc : 0 ≤ c := mul_nonneg (interpolationConst_nonneg _) (Real.rpow_nonneg hM _)
  obtain ⟨K, hK, hk⟩ := sublinear_power hθ ht
    (by positivity : 0 ≤ (d : ℝ) * c ^ 2) hε
  refine ⟨K, hK, fun B m g r p hm hm' hg hg' hp h4 h => ?_⟩
  have hr := hg.trans hg'
  have h4' : p ≤ c * r ^ θ :=
    h4.trans (mul_le_mul
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hm hm' (sub_nonneg.mpr ht.le))
        (interpolationConst_nonneg d))
      (Real.rpow_le_rpow hg hg' hθ) (Real.rpow_nonneg hg _) hc)
  rw [mul_assoc, ← sq] at h
  refine h.trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp h4' 2)
    (Nat.cast_nonneg d)).trans ?_)
  rw [mul_pow, ← mul_assoc, ← Real.rpow_mul_natCast hr, mul_comm θ, Real.rpow_natCast_mul hr]
  exact hk _ (sq_nonneg _)

/-- Subquadratic growth of the convection in the energy dual on a mass ball. -/
theorem convection_absorb {M ε : ℝ} (hM : 0 ≤ M) (hε : 0 < ε) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x : D.VGraph, ‖D.VEmbed x‖ ≤ M →
      ‖D.trilinear hd x x‖ ≤ K + ε * ‖x‖ ^ 2 := by
  obtain ⟨K, hK, hk⟩ := convection_scalar hd hM hε
  exact ⟨K, hK, fun x hx => hk _ _ _ _ _ (norm_nonneg _) hx (norm_nonneg _)
    (WithLp.norm_snd_le D.Velocity x.val) (norm_nonneg (D.VEmbedFour hd x))
    (D.VEmbedFour_interpolation hd x) (D.trilinear_dual_le hd x x)⟩

private theorem rhs_scalar {ε K ν x F v w z : ℝ} (hε : 0 < ε)
    (hv : |v| ≤ x) (hw : |w| ≤ K + ε / 2 * x ^ 2) (hz : |z| ≤ F) :
    |-ν * v - w + z| ≤
      (|ν| ^ 2 / (4 * (ε / 2)) + K + 1 ^ 2 / (4 * ε)) + ε * (x ^ 2 + F ^ 2) := by
  refine (abs_add_le _ _).trans ((add_le_add_left (abs_sub _ _) _).trans ?_)
  rw [abs_mul, abs_neg]
  linarith only [mul_le_mul_of_nonneg_left hv (abs_nonneg ν),
    linear_absorb (half_pos hε) |ν| x, hw, hz, linear_absorb hε 1 F]

theorem test_rhs_absorb {M ε ν : ℝ} (hM : 0 ≤ M) (hε : 0 < ε) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (x z : D.VGraph) (F : D.VDual),
      ‖D.VEmbed x‖ ≤ M → ‖z‖ ≤ 1 →
      |-ν * ⟪z.val.snd, x.val.snd⟫ - D.trilinear hd x x z + F z| ≤
        K + ε * (‖x‖ ^ 2 + ‖F‖ ^ 2) := by
  obtain ⟨K, hK, hk⟩ := D.convection_absorb hd hM (half_pos hε)
  refine ⟨|ν| ^ 2 / (4 * (ε / 2)) + K + 1 ^ 2 / (4 * ε), by positivity,
    fun x z F hx hz => ?_⟩
  have eval (G : D.VDual) : |G z| ≤ ‖G‖ :=
    (G.le_opNorm z).trans (mul_le_of_le_one_right (norm_nonneg G) hz)
  have hz' := (WithLp.norm_snd_le D.Velocity z.val).trans hz
  have hgrad : |⟪z.val.snd, x.val.snd⟫| ≤ ‖x‖ :=
    (abs_real_inner_le_norm _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) hz').trans
      (WithLp.norm_snd_le D.Velocity x.val))
  exact rhs_scalar hε hgrad ((eval _).trans (hk x hx)) (eval F)

end NavierStokes.Domain
