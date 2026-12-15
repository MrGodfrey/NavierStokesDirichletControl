module

public import Mathlib.Analysis.Normed.Operator.Bilinear
public import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Small corrections to a linear response

In the strong step, `w₀` is the linear solution with the given data and
`B x y` is the zero-data response to the negative convection term. For
the boundary step the approximate field can have a nonzero trace. Its
two mixed interactions therefore admit a separate domain `U`, while the
correction lives in the complete zero-data space `X`.

The estimates use only the operator norms and data bounds. They are
uniform across time intervals when these input bounds are uniform.
Uniqueness below is local to the ball of radius `2*r`.
-/

@[expose] public section

open Set Metric
open scoped NNReal

namespace NavierStokes.Energy

variable {X U : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup U] [NormedSpace ℝ U]
  {r K : ℝ} {x y w₀ v₀ : X}

/-- The quadratic difference is expanded in the given order, so no
symmetry of the convection operator is required. -/
theorem response_difference (L : X →L[ℝ] X) (B : X →L[ℝ] X →L[ℝ] X)
    (hB : ‖B‖ ≤ K) (hx : ‖x‖ ≤ 2 * r) (hy : ‖y‖ ≤ 2 * r)
    (w₀ v₀ : X) :
    ‖(w₀ + L x + B x x) - (v₀ + L y + B y y)‖ ≤
      ‖w₀ - v₀‖ + (‖L‖ + 4 * K * r) * ‖x - y‖ := by
  have diff : (w₀ + L x + B x x) - (v₀ + L y + B y y) =
      (w₀ - v₀) + (L (x-y) + B (x-y) x + B y (x-y)) := by
    rw [map_sub, map_sub, sub_apply, map_sub]
    abel
  rw [diff]
  refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
  refine norm_add₃_le.trans ?_
  have h₁ := B.le_of_opNorm₂_le_of_le hB (le_refl ‖x-y‖) hx
  have h₂ := B.le_of_opNorm₂_le_of_le hB hy (le_refl ‖x-y‖)
  linarith only [L.le_opNorm (x-y), h₁, h₂]

/-- The small solution depends locally Lipschitz continuously on the
linear response, with constant two on the same ball. -/
theorem small_response_lipschitz {L : X →L[ℝ] X} {B : X →L[ℝ] X →L[ℝ] X}
    (hB : ‖B‖ ≤ K) (hsmall : ‖L‖ + 4 * K * r ≤ 1/2)
    (hx : ‖x‖ ≤ 2 * r) (hy : ‖y‖ ≤ 2 * r)
    (hex : x = w₀ + L x + B x x) (hey : y = v₀ + L y + B y y) :
    ‖x - y‖ ≤ 2 * ‖w₀ - v₀‖ := by
  have h := response_difference L B hB hx hy w₀ v₀
  rw [← hex, ← hey] at h
  linarith only [h, mul_le_mul_of_nonneg_right hsmall (norm_nonneg (x-y))]

variable [CompleteSpace X]

/-- Banach's theorem with the mixed terms already combined in `L`.
The radius is chosen from any bound on the linear response, but the
error estimate uses its actual norm. -/
theorem small_linear_quadratic (L : X →L[ℝ] X) (B : X →L[ℝ] X →L[ℝ] X)
    (hB : ‖B‖ ≤ K) (h₀ : ‖w₀‖ ≤ r) (hsmall : ‖L‖ + 4 * K * r ≤ 1/2) :
    ∃ w : X, w = w₀ + L w + B w w ∧ ‖w‖ ≤ 2 * ‖w₀‖ ∧
      ‖w - w₀‖ ≤ 2 * (‖L‖ + 2 * K * ‖w₀‖) * ‖w₀‖ ∧
      ∀ v₀ v : X, ‖v‖ ≤ 2 * r → v = v₀ + L v + B v v →
        ‖w - v‖ ≤ 2 * ‖w₀ - v₀‖ := by
  let f := fun x : X => w₀ + L x + B x x
  let S := closedBall (0 : X) (2 * r)
  have hr := (norm_nonneg _).trans h₀
  have hz : (0 : X) ∈ S := mem_closedBall_zero_iff.mpr (by rw [norm_zero]; positivity)
  have hmaps : MapsTo f S S := by
    intro x hx
    have hx' := mem_closedBall_zero_iff.mp hx
    have h := response_difference L B hB hx' (mem_closedBall_zero_iff.mp hz) w₀ 0
    simp only [map_zero, add_zero, sub_zero] at h
    apply mem_closedBall_zero_iff.mpr
    change ‖w₀ + L x + B x x‖ ≤ 2 * r
    linarith only [h, hx', h₀, mul_le_mul_of_nonneg_right hsmall (norm_nonneg x)]
  let k : ℝ≥0 := ⟨1/2, by norm_num⟩
  have hlip : LipschitzOnWith k f S := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    rw [dist_eq_norm, dist_eq_norm]
    have h := response_difference L B hB (mem_closedBall_zero_iff.mp hx)
      (mem_closedBall_zero_iff.mp hy) w₀ w₀
    rw [sub_self, norm_zero, zero_add] at h
    exact h.trans (mul_le_mul_of_nonneg_right hsmall (norm_nonneg _))
  have hk : k < 1 := by change (1 : ℝ) / 2 < 1; norm_num
  have hcon : ContractingWith k (hmaps.restrict f S S) :=
    ⟨hk, hmaps.lipschitzOnWith_iff_restrict.mp hlip⟩
  have hcomplete : IsComplete S := isClosed_closedBall.isComplete
  obtain ⟨w, hw, he, _⟩ := ContractingWith.exists_fixedPoint' hcomplete hmaps hcon hz
    (edist_ne_top _ _)
  have heq : w = w₀ + L w + B w w := he.eq.symm
  have hstable : ∀ v₀ v : X, ‖v‖ ≤ 2 * r → v = v₀ + L v + B v v →
      ‖w - v‖ ≤ 2 * ‖w₀ - v₀‖ :=
    fun _ _ hv hv' => small_response_lipschitz hB hsmall
      (mem_closedBall_zero_iff.mp hw) hv heq hv'
  have hw' : ‖w‖ ≤ 2 * ‖w₀‖ := by
    simpa only [sub_zero] using hstable 0 0 (mem_closedBall_zero_iff.mp hz) (by simp)
  refine ⟨w, heq, hw', ?_, hstable⟩
  have hdiff : w - w₀ = L w + B w w := by
    rw [sub_eq_iff_eq_add]
    exact heq.trans (by abel)
  rw [hdiff]
  refine (norm_add_le _ _).trans ?_
  linarith only [L.le_opNorm_of_le hw', B.le_of_opNorm₂_le_of_le hB hw' hw']

/-- Boundary correction in `eq:normalw`. The approximate velocity `z`
can have a nonzero trace, so the mixed operators act on `U × X` and
`X × U`. Each includes the linear zero-data solution operator. -/
theorem small_mixed_correction (P : U →L[ℝ] X →L[ℝ] X) (Q : X →L[ℝ] U →L[ℝ] X)
    (B : X →L[ℝ] X →L[ℝ] X) {z : U} {m : ℝ}
    (hP : ‖P‖ ≤ K) (hQ : ‖Q‖ ≤ K) (hB : ‖B‖ ≤ K)
    (hz : ‖z‖ ≤ m) (h₀ : ‖w₀‖ ≤ r) (hsmall : 4 * K * (m + 2 * r) ≤ 1) :
    ∃ w : X, w = w₀ + P z w + Q w z + B w w ∧ ‖w‖ ≤ 2 * ‖w₀‖ ∧
      ‖w - w₀‖ ≤ 4 * K * (‖z‖ + ‖w₀‖) * ‖w₀‖ ∧
      (∀ v₀ v : X, ‖v‖ ≤ 2 * r → v = v₀ + P z v + Q v z + B v v →
        ‖w - v‖ ≤ 2 * ‖w₀ - v₀‖) ∧
      ∀ v : X, ‖v‖ ≤ 2 * r → v = w₀ + P z v + Q v z + B v v → v = w := by
  let L := P z + Q.flip z
  have hK := (norm_nonneg B).trans hB
  have hL : ‖L‖ ≤ 2 * K * ‖z‖ := by
    have hq := Q.flip.le_opNorm z
    rw [ContinuousLinearMap.opNorm_flip] at hq
    have hp := P.le_opNorm z
    refine (norm_add_le _ _).trans ?_
    linarith only [hq, hp, mul_le_mul_of_nonneg_right hP (norm_nonneg z),
      mul_le_mul_of_nonneg_right hQ (norm_nonneg z)]
  have hσ : ‖L‖ + 4 * K * r ≤ 1/2 := by
    linarith only [hL, hsmall, mul_le_mul_of_nonneg_left hz hK]
  obtain ⟨w, hw, hnorm, herr, hstable⟩ := small_linear_quadratic L B hB h₀ hσ
  have hrewrite (a x : X) : a + L x + B x x = a + P z x + Q x z + B x x := by
    simp only [L, add_apply, ContinuousLinearMap.flip_apply, add_assoc]
  have hdist : ∀ v₀ v : X, ‖v‖ ≤ 2 * r → v = v₀ + P z v + Q v z + B v v →
      ‖w - v‖ ≤ 2 * ‖w₀ - v₀‖ := by
    intro v₀ v hv he
    exact hstable v₀ v hv (he.trans (hrewrite _ _).symm)
  refine ⟨w, hw.trans (hrewrite _ _), hnorm, ?_, hdist, ?_⟩
  · linarith only [herr, mul_le_mul_of_nonneg_right hL (norm_nonneg w₀)]
  · intro v hv he
    have h := hdist w₀ v hv he
    rw [sub_self, norm_zero, mul_zero] at h
    exact (sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm h (norm_nonneg _)))).symm

/-- The same operator for all three interactions. -/
theorem small_correction (B : X →L[ℝ] X →L[ℝ] X) {z : X} {m : ℝ}
    (hB : ‖B‖ ≤ K) (hz : ‖z‖ ≤ m) (h₀ : ‖w₀‖ ≤ r)
    (hsmall : 4 * K * (m + 2 * r) ≤ 1) :
    ∃ w : X, w = w₀ + B z w + B w z + B w w ∧ ‖w‖ ≤ 2 * ‖w₀‖ ∧
      ‖w - w₀‖ ≤ 4 * K * (‖z‖ + ‖w₀‖) * ‖w₀‖ ∧
      (∀ v₀ v : X, ‖v‖ ≤ 2 * r → v = v₀ + B z v + B v z + B v v →
        ‖w - v‖ ≤ 2 * ‖w₀ - v₀‖) ∧
      ∀ v : X, ‖v‖ ≤ 2 * r → v = w₀ + B z v + B v z + B v v → v = w :=
  small_mixed_correction B B B hB hB hB hz h₀ hsmall

/-- Taking the mixed field to be zero gives `eq:strongstep` from the
linear estimate. The second bound gives the quadratic linearisation error
also used in the three-dimensional step. -/
theorem small_strong_step (B : X →L[ℝ] X →L[ℝ] X) (hB : ‖B‖ ≤ K)
    (h₀ : ‖w₀‖ ≤ r) (hsmall : 8 * K * r ≤ 1) :
    ∃ w : X, w = w₀ + B w w ∧ ‖w‖ ≤ 2 * ‖w₀‖ ∧
      ‖w - w₀‖ ≤ 4 * K * ‖w₀‖ ^ 2 ∧
      (∀ v₀ v : X, ‖v‖ ≤ 2 * r → v = v₀ + B v v → ‖w - v‖ ≤ 2 * ‖w₀ - v₀‖) ∧
      ∀ v : X, ‖v‖ ≤ 2 * r → v = w₀ + B v v → v = w := by
  have h := small_correction B hB (norm_zero (E := X)).le h₀
    (by linarith only [hsmall])
  simpa only [map_zero, zero_apply, add_zero, norm_zero, zero_add, sq, mul_assoc] using h

/-- One smallness threshold for both the approximate field and the linear
response. A common bound `D * ε` need only be used to check smallness.
The radius in the solution theorem still uses the sharper bound `r`. -/
theorem correction_smallness {m D ε : ℝ} (hK : 0 ≤ K) (hD : 0 ≤ D)
    (hε : 0 ≤ ε) (hscale : ε ≤ 1 / (1 + 12 * K * D))
    (hm : m ≤ D * ε) (hr : r ≤ D * ε) :
    4 * K * (m + 2 * r) ≤ 1 := by
  have h := (le_div_iff₀ (by positivity : 0 < 1 + 12 * K * D)).mp hscale
  linarith only [mul_le_mul_of_nonneg_left hm hK, mul_le_mul_of_nonneg_left hr hK, h, hε]

end NavierStokes.Energy
