module

public import NavierStokes.Energy.MixedGraph
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The skew form for free normal velocity on a boundary patch

There is no integration by parts at the patch. Cancellation follows from
antisymmetrization of the final two slots.
-/

@[expose] public section

open Set MeasureTheory
open scoped RealInnerProductSpace

noncomputable section

namespace NavierStokes

namespace Energy


variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

abbrev SkewForm (U : Type*) [NormedAddCommGroup U] [InnerProductSpace ℝ U] :=
  U →L[ℝ] U →L[ℝ] U →L[ℝ] ℝ

def pullbackTrilinear {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (T : E →L[ℝ] G →L[ℝ] E →L[ℝ] ℝ) (j : V →L[ℝ] E) (A : V →L[ℝ] G) :
    SkewForm V :=
  (j.precomp (σ := RingHom.id ℝ) (τ := RingHom.id ℝ) ℝ).postcomp
    (σ := RingHom.id ℝ) V ∘L T.bilinearComp j A

def halfDiff {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (T R : V →L[ℝ] X) : V →L[ℝ] X :=
  (1 / 2 : ℝ) • (T - R)

def skewLast (T : V →L[ℝ] V →L[ℝ] V →L[ℝ] ℝ) :
    V →L[ℝ] V →L[ℝ] V →L[ℝ] ℝ :=
  let R : V →L[ℝ] V →L[ℝ] V →L[ℝ] ℝ :=
    (ContinuousLinearMap.flipₗᵢ ℝ V V ℝ).toContinuousLinearEquiv.toContinuousLinearMap.comp T
  halfDiff (X := V →L[ℝ] V →L[ℝ] ℝ) T R

theorem skewLast_apply (T : V →L[ℝ] V →L[ℝ] V →L[ℝ] ℝ) (x y z : V) :
    skewLast T x y z = (1 / 2 : ℝ) * (T x y z - T x z y) := rfl

variable [CompleteSpace V]

def negativeRiesz : StrongDual ℝ V →L[ℝ] V :=
  -(InnerProductSpace.toDual ℝ V).symm.toContinuousLinearEquiv.toContinuousLinearMap

def skewDrift (T : V →L[ℝ] V →L[ℝ] V →L[ℝ] ℝ) :
    V →L[ℝ] V →L[ℝ] V :=
  ((ContinuousLinearMap.compL ℝ V (StrongDual ℝ V) V) negativeRiesz).comp T

theorem skewDrift_test (T : V →L[ℝ] V →L[ℝ] V →L[ℝ] ℝ) (x y z : V) :
    ⟪z, skewDrift T x y⟫ = -T x y z := by
  change ⟪z, -((InnerProductSpace.toDual ℝ V).symm (T x y))⟫ = _
  rw [inner_neg_right, real_inner_comm, ← InnerProductSpace.toDual_apply_apply,
    (InnerProductSpace.toDual ℝ V).apply_symm_apply]

end Energy

namespace Domain

set_option maxHeartbeats 650000

variable {d : ℕ} (D : Domain d) (Γ : Set (Point d))

def normalGradient : D.NormalGraph Γ →L[ℝ] D.Derivs (Point d) :=
  ((WithLp.sndL 2 ℝ D.Velocity (D.Derivs (Point d))).comp
    (D.gradientGraph (Point d)).subtypeL).comp (D.NormalGraph Γ).subtypeL

@[simp] theorem normalGradient_apply (x : D.NormalGraph Γ) :
    D.normalGradient Γ x = x.val.val.snd := rfl

theorem normalGradient_le (x : D.NormalGraph Γ) : ‖x.val.val.snd‖ ≤ ‖x‖ :=
  WithLp.norm_snd_le D.Velocity x.val.val

variable (hd : d = 2 ∨ d = 3)

def normalTrilinear :
    Energy.SkewForm (D.NormalGraph Γ) :=
  Energy.pullbackTrilinear (V := D.NormalGraph Γ) (E := D.VelocityFour) (G := D.Derivs (Point d))
    D.mixedTrilinear (D.normalEmbedFour Γ hd) (D.normalGradient Γ)

def mixedSkew :
    Energy.SkewForm (D.NormalGraph Γ) :=
  @Energy.skewLast (D.NormalGraph Γ) _ (D.normalGraphInnerProduct Γ) (D.normalTrilinear Γ hd)

theorem mixedSkew_apply (u v z : D.NormalGraph Γ) :
    D.mixedSkew Γ hd u v z = (1 / 2 : ℝ) *
      (D.mixedTrilinear (D.normalEmbedFour Γ hd u) v.val.val.snd (D.normalEmbedFour Γ hd z) -
       D.mixedTrilinear (D.normalEmbedFour Γ hd u) z.val.val.snd (D.normalEmbedFour Γ hd v)) :=
  @Energy.skewLast_apply (D.NormalGraph Γ) _ (D.normalGraphInnerProduct Γ)
    (D.normalTrilinear Γ hd) u v z

theorem mixedSkew_diag (u v : D.NormalGraph Γ) : D.mixedSkew Γ hd u v v = 0 := by
  rw [D.mixedSkew_apply Γ hd, sub_self, mul_zero]

theorem mixedSkew_le (x z : D.NormalGraph Γ) :
    |D.mixedSkew Γ hd x x z| ≤ (d : ℝ) * ‖D.normalEmbedFour Γ hd x‖ *
      (‖x‖ * ‖D.normalEmbedFour Γ hd z‖ + ‖z‖ * ‖D.normalEmbedFour Γ hd x‖) := by
  have h (u v : D.NormalGraph Γ) :
      |D.mixedTrilinear (D.normalEmbedFour Γ hd x) u.val.val.snd (D.normalEmbedFour Γ hd v)| ≤
        (d : ℝ) * ‖D.normalEmbedFour Γ hd x‖ * (‖u‖ * ‖D.normalEmbedFour Γ hd v‖) := by
    rw [← mul_assoc]
    exact (D.mixedTrilinear_le _ _ _).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (D.normalGradient_le Γ u) (by positivity)) (norm_nonneg _))
  rw [D.mixedSkew_apply Γ hd, abs_mul, abs_of_nonneg (show 0 ≤ (1 / 2 : ℝ) by norm_num), mul_add]
  exact (mul_le_of_le_one_left (abs_nonneg _) (by norm_num)).trans
    ((abs_sub _ _).trans (add_le_add (h x z) (h z x)))

end Domain
end NavierStokes
