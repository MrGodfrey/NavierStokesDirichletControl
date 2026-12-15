module

public import NavierStokes.Linear.SmoothingAmplitude
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # Time derivatives of the quadratic wave stress -/


@[expose] public section

open Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology NNReal
noncomputable section
namespace NavierStokes.Linear

open Domain Strong Stokes

open scoped ContDiff
namespace Smoothing


variable {E G H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {a b A B C : ℝ} {k : ℕ}

theorem CompactJet.product {f : ℝ → E} {g : ℝ → G}
    (hf : CompactJet a b k A f) (hg : CompactJet a b k B g) (T : E →L[ℝ] G →L[ℝ] H)
    (hc : 0 ≤ C) (hb : ∀ x y, ‖T x y‖ ≤ C * ‖x‖ * ‖y‖) :
    CompactJet a b k (C * (2^k * A * B)) (fun t => T (f t) (g t)) := by
  refine ⟨(T.contDiff.comp hf.smooth).clm_apply hg.smooth,?_,fun t ht => ?_⟩
  · refine Subset.trans (closure_mono fun t ht => ?_) hf.support
    change T (f t) (g t) ≠ 0 at ht
    intro he
    change f t = 0 at he
    simp [he] at ht
  have hA := (hf.bound t ht).nonneg
  have hB := (hg.bound t ht).nonneg
  exact ((hf.bound t ht).bilinear (hg.bound t ht) hf.smooth.contDiffOn hg.smooth.contDiffOn
    isOpen_Ioo ht T).mono (mul_le_mul_of_nonneg_right (T.opNorm_le_bound₂ hc hb) (by positivity))

variable {n : ℕ} {D : Domain n}

def bundle (F : E → G → H) (C : ℝ) (h : ∀ x y, ‖F x y‖ ≤ C*‖x‖*‖y‖)
    (h₁ : ∀ x y z, F (x+y) z = F x z + F y z)
    (h₂ : ∀ (c : ℝ) x z, F (c • x) z = c • F x z)
    (h₃ : ∀ x y z, F x (y+z) = F x y + F x z)
    (h₄ : ∀ (c : ℝ) x z, F x (c • z) = c • F x z) : E →L[ℝ] G →L[ℝ] H :=
  (LinearMap.mk₂ ℝ F h₁ h₂ h₃ h₄).mkContinuous₂ C h

def stressDual (D : Domain n) : D.VelocityFour →L[ℝ] D.VelocityFour →L[ℝ] D.VGraph →L[ℝ] ℝ := by
  let F := fun u v : D.VelocityFour => -D.fluxDual u v
  have hb (u v : D.VelocityFour) : ‖F u v‖ ≤ (n : ℝ) * ‖u‖ * ‖v‖ := by
    rw [show F u v = -D.fluxDual u v from rfl, norm_neg (D.fluxDual u v)]
    exact D.fluxDual_le u v
  refine bundle (E := D.VelocityFour) (G := D.VelocityFour) (H := D.VGraph →L[ℝ] ℝ) F n hb ?_ ?_ ?_ ?_
  all_goals
    intros
    apply ContinuousLinearMap.ext
    intro w
    simp [F, D.fluxDual_apply, map_add, map_smul]

theorem stressDual_apply (u v : D.VelocityFour) (w : D.VGraph) :
    stressDual D u v w = D.mixedTrilinear u w.val.snd v := by
  change (-D.fluxDual u v) w = _
  rw [neg_apply,D.fluxDual_apply,neg_neg]

theorem stressDual_eq {u v : D.VelocityFour} {x y : D.Velocity} (w : D.VGraph)
    (hu : ⇑u =ᵐ[D.bulk] x) (hv : ⇑v =ᵐ[D.bulk] y) :
    stressDual D u v w = stress w x y := by
  rw [stressDual_apply,D.mixedTrilinear_apply,stress]
  apply Finset.sum_congr rfl
  intro i _
  apply integral_congr_ae
  filter_upwards [hu,hv] with z hx hy
  rw [stressRow,hx,hy]

theorem stressDual_bound (x y : D.VelocityFour) : ‖stressDual D x y‖ ≤ (n:ℝ) * ‖x‖ * ‖y‖ := by
  have h : stressDual D x y = -D.fluxDual x y := rfl
  rw [h, norm_neg (D.fluxDual x y)]
  exact D.fluxDual_le x y

theorem CompactJet.applied {f : ℝ → G →L[ℝ] ℝ} {v : ℝ → G}
    (hf : CompactJet a b k A f)
    (hv : ContDiffOn ℝ ∞ v (Ioo a b)) (hj : ∀ t ∈ Ioo a b, JetBound k v t B) :
    Amplitude a b k (2^k*A*B) (fun t => f t (v t)) :=
  hf.boundedPair hv hj (ContinuousLinearMap.id ℝ _) (fun u t => u.le_opNorm t)

theorem CompactJet.product_applied {f g : ℝ → E} {v : ℝ → G}
    (hf : CompactJet a b k A f) (hg : CompactJet a b k A g)
    (hv : ContDiffOn ℝ ∞ v (Ioo a b)) (hj : ∀ t ∈ Ioo a b, JetBound k v t B)
    (T : E →L[ℝ] E →L[ℝ] G →L[ℝ] ℝ)
    (hc : 0 ≤ C) (hb : ∀ x y, ‖T x y‖ ≤ C * ‖x‖ * ‖y‖) :
    Amplitude a b k (2^k*(C * (2^k * A * A))*B) (fun t => T (f t) (g t) (v t)) :=
  (hf.product hg T hc hb).applied hv hj

end Smoothing
end NavierStokes.Linear
