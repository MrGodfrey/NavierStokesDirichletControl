module

public import NavierStokes.Observability.HeatOriginal
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp

/-!
# Pointwise comparison with the original weighted heat norm

The comparison constant depends only on the fixed spatial weight.
The powers of the Carleman parameters are not absorbed in that constant.
-/

@[expose] public section

open Set MeasureTheory Filter InnerProductSpace
open scoped ContDiff Topology RealInnerProductSpace

noncomputable section

namespace NavierStokes.Observability.Heat

variable {d : ℕ} {D : Domain d}

/-- The standard weighted scalar heat norm written with independent
arguments for the jet (value, norm of gradient, time derivative, Laplacian). -/
def density (L w a y g p z : ℝ) :=
  Real.exp (-2*a) * ((p^2 + z^2) / w + L^2*w*g^2 + L^4*w^3*y^2)

/-- Weighted density in the original variables. -/
def original (η : Point d → ℝ) (L s l : ℝ) (y : ℝ → Point d → ℝ) (t : ℝ) (x : Point d) :=
  density L (weight η L s l t x) (phase η L s l t x)
    (y t x) ‖gradient (y t) x‖ (dt y t x) (lap (y t) x)

namespace SpatialBounds

variable {W : Set (Point d)} {F : D.SpatialWeight W} (B : SpatialBounds F)
    {L l s t : ℝ} {y : ℝ → Point d → ℝ}

theorem phase_controls (hL : B.threshold ≤ L) (hs : l^4+l^8 ≤ s)
    (ht : t ∈ Ioo 0 l) {x : Point d} (hx : x ∈ closure D.carrier) :
    let w := weight F.f L s l t x
    let a := phase F.f L s l
    1 ≤ w ∧ dot (a t) (a t) x ≤ B.M * L^2 * w^2 ∧
      |lap (a t) x + dt a t x| ≤ 6 * B.M * L^2 * w^2 := by
  have h₀ := B.threshold_large hL
  have h₁ : 1 ≤ L := by linarith
  have hl := zero_le_one.trans h₁
  let w := weight F.f L s l t x
  have hx' : F.f x ∈ Icc 0 1 := ⟨F.toDefining.nonneg hx,F.upper _ hx⟩
  have hw : 1 ≤ w := h₁.trans (X_large h₀ hx' hs ht)
  have hw₀ := zero_le_one.trans hw
  have hM := B.large
  have hm := zero_le_one.trans hM
  have H := B.bounds x hx
  refine ⟨hw,?_,?_⟩
  · have he : dot (phase F.f L s l t) (phase F.f L s l t) x =
        L^2*w^2*dot F.f F.f x := by
      unfold dot w
      rw [phase_grad F.smooth,real_inner_smul_left,real_inner_smul_right]
      ring
    rw [he,show B.M * L^2 * w^2 = L^2*w^2*B.M by ring]
    exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans H.slope) (by positivity)
  · have hdt : |dt (phase F.f L s l) t x| ≤ 4*w^2 := by
      rw [phase_time F.smooth L s ht]
      exact (weighted_time_bounds h₀ hx' hs ht).2.1
    have h₃ : |L*dot F.f F.f x + lap F.f x| ≤ 2*L*B.M := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul,abs_of_nonneg hl]
      linarith only [H.lap,mul_le_mul_of_nonneg_left H.slope hl,le_mul_of_one_le_left hm h₁]
    have h₄ : |lap (phase F.f L s l t) x| ≤ 2*L^2*w*B.M := by
      rw [phase_lap F.smooth,abs_mul,abs_neg,abs_of_nonneg
        (show 0 ≤ L*w by positivity)]
      exact (mul_le_mul_of_nonneg_left h₃ (show 0 ≤ L*w by positivity)).trans_eq (by ring)
    refine (abs_add_le _ _).trans ((add_le_add h₄ hdt).trans ?_)
    have h₅ := mul_le_mul_of_nonneg_left (show w ≤ w^2 by nlinarith)
      (show 0 ≤ L^2*B.M by positivity)
    have h₆ := le_mul_of_one_le_left (sq_nonneg w)
      (one_le_mul_of_one_le_of_one_le (one_le_pow₀ h₁ (n := 2)) hM)
    change _ ≤ 6 * B.M * L^2 * w^2
    linarith only [h₅,h₆]

/-- Conversion constant, independent of λ and the time interval. -/
def comparison := 4 + (32 * B.M + 2) / B.δ + (288 * B.M^2 + 2 * B.M + 1) / B.m^2

theorem comparison_pos : 0 < B.comparison := by
  have hm := B.small.1
  have hd := B.δ_mem.1
  have hM := zero_lt_one.trans_le B.large
  unfold comparison
  positivity

private theorem convert_density {w A G P Y U Z S : ℝ} (hw : 1 ≤ w)
    (hU : 0 ≤ U) (hZ : 0 ≤ Z) (hS : 0 ≤ S) (hy : A * Y = U)
    (hG : A * G ≤ 2*Z + 2*U*(B.M*L^2*w^2))
    (hP : A * P ≤ 2*S + 4*(8*B.M*L^2*w^2*Z + 72*B.M^2*L^4*w^4*U)) :
    A * (P / w + L^2*w*G + L^4*w^3*Y) ≤
      B.comparison * (B.m^2 * L^4*w^3*U + B.δ*L^2*w*Z + S/2) := by
  have hw₀ := zero_lt_one.trans_le hw
  have hm := B.small.1
  have hd := B.δ_mem.1
  have hM := zero_lt_one.trans_le B.large
  have h₁ : 4 ≤ B.comparison := by
    unfold comparison
    exact (le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity))
  have h₂ : 32*B.M + 2 ≤ B.comparison * B.δ := by
    rw [← div_le_iff₀ hd]
    exact (le_add_of_nonneg_left (by norm_num : (0:ℝ) ≤ 4)).trans
      (le_add_of_nonneg_right (by positivity))
  have h₃ : 288*B.M^2 + 2*B.M + 1 ≤ B.comparison * B.m^2 := by
    rw [← div_le_iff₀ (sq_pos_of_pos hm),comparison]
    exact le_add_of_nonneg_left (by positivity)
  have h₄ : A * (P / w) ≤ 2*S + 32*B.M*L^2*w*Z + 288*B.M^2*L^4*w^3*U := by
    rw [← mul_div_assoc,div_le_iff₀ hw₀]
    linarith only [hP,le_mul_of_one_le_right hS hw]
  have he := mul_le_mul_of_nonneg_left hG (show 0 ≤ L^2*w by positivity)
  have hf := congrArg (fun x => L^4*w^3*x) hy
  linarith only [h₄,he,hf,mul_le_mul_of_nonneg_right h₁ hS,
    mul_le_mul_of_nonneg_right h₂ (show 0 ≤ L^2*w*Z by positivity),
    mul_le_mul_of_nonneg_right h₃ (show 0 ≤ L^4*w^3*U by positivity)]

theorem original_le (hL : B.threshold ≤ L) (hs : l^4+l^8 ≤ s)
    (hy : Regular (Ioo 0 l) y) (ht : t ∈ Ioo 0 l) {x : Point d} (hx : x ∈ closure D.carrier) :
    let u := conjugate (phase F.f L s l) y
    original F.f L s l y t x ≤ B.comparison * B.target (u t) (dt u t) L s l t x := by
  have ha := phase_regular F.smooth L s l
  let a := phase F.f L s l
  let u := conjugate a y
  obtain ⟨hw,h₁,h₂⟩ := B.phase_controls hL hs ht hx
  have hG := (original_gradient_bound ha hy ht x).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left h₁ (by positivity)))
  have hP := (original_second_bound ha hy ht x).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (correction_bound a y t x h₁ h₂) (by norm_num)))
  have hm : Real.exp (-2 * a t x) * (y t x)^2 = (u t x)^2 := by
    rw [show -2 * a t x = -a t x + -a t x by ring,Real.exp_add,← sq,← mul_pow]
    rfl
  exact B.convert_density hw (sq_nonneg _) (sq_nonneg _)
    (add_nonneg (sq_nonneg _) (sq_nonneg _)) hm hG hP

end SpatialBounds

end NavierStokes.Observability.Heat
