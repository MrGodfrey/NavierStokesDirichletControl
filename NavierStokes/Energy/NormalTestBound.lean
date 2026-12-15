module

public import NavierStokes.Energy.NormalScalar
public import NavierStokes.Energy.NormalFour

/-!
# Uniform estimate on unit mixed graph tests
-/

@[expose] public section

open Set
open scoped RealInnerProductSpace

namespace NavierStokes.Domain

variable {d : ℕ} (D : Domain d) (Γ : Set (Point d)) (hd : d = 2 ∨ d = 3)

private theorem normal_linear_bound {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (J : V →L[ℝ] D.VelocityFour) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ x, ‖J x‖ ≤ A * ‖x‖ :=
  ⟨‖J‖, norm_nonneg _, J.le_opNorm⟩

set_option maxHeartbeats 500000 in
theorem normal_test_bound {M ε : ℝ} (hM : 0 ≤ M) (hε : 0 < ε) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x z : D.NormalGraph Γ, ‖D.normalEmbed Γ x‖ ≤ M → ‖z‖ ≤ 1 →
      ∀ B : ℝ, |B| ≤ (d : ℝ) * ‖D.normalEmbedFour Γ hd x‖ *
        (‖x‖ * ‖D.normalEmbedFour Γ hd z‖ + ‖z‖ * ‖D.normalEmbedFour Γ hd x‖) →
      |-1 * ⟪z.val.val.snd, x.val.val.snd⟫ - B| ≤ K + ε * ‖x‖ ^ 2 := by
  obtain ⟨A, hA, hAx⟩ := normal_linear_bound D (V := D.NormalGraph Γ) (D.normalEmbedFour Γ hd)
  obtain ⟨K, hK, hk⟩ := Energy.Galerkin.quarter_skew_bound (Nat.cast_nonneg d)
    hA (D.sobolevSixConst_nonneg hd) hM hε
  refine ⟨K, hK, fun x z hx hz B hB => ?_⟩
  have haj : ‖D.normalEmbedFour Γ hd z‖ ≤ A :=
    (hAx z).trans (mul_le_of_le_one_right hA hz)
  have hg : |⟪z.val.val.snd, x.val.val.snd⟫| ≤ ‖x‖ :=
    (abs_real_inner_le_norm _ _).trans
      ((mul_le_of_le_one_left (norm_nonneg _) ((WithLp.norm_snd_le D.Velocity z.val.val).trans
        hz)).trans (WithLp.norm_snd_le D.Velocity x.val.val))
  exact hk _ _ _ _ _ _ _ (norm_nonneg _) (norm_nonneg _) hx (norm_nonneg _) (hAx x)
    (D.normalEmbedFour_interpolation Γ hd x) hz haj hg hB

end NavierStokes.Domain
