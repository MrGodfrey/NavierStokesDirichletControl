module

public import NavierStokes.Observability.HeatEndpoint
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-!
# Decay of the endpoint energy

The two terms in the conjugated energy containing |∇a|² cancel.
After multiplying by q, the remaining coefficients are bounded uniformly.
Only a uniform integral H¹ bound on the original unknown is needed.
-/

@[expose] public section

open Set MeasureTheory Filter InnerProductSpace
open scoped ContDiff Topology RealInnerProductSpace

noncomputable section

namespace NavierStokes.Observability.Heat

variable {d : ℕ} {D : Domain d}

variable {I : Set ℝ} {a y : ℝ → Point d → ℝ} {L s l t : ℝ}

theorem energy_eq (ha : Regular I a) (hy : Regular I y) (ht : t ∈ I) (x : Point d) :
    energy (conjugate a y t) (potential a t) x =
      Real.exp (-2 * a t x) * (dot (y t) (y t) x - 2 * y t x * dot (a t) (y t) x +
        dt a t x * (y t x)^2) := by
  unfold energy potential dot
  rw [conjugate_gradient ha hy ht,Pi.add_apply,inner_add_left,inner_add_right,inner_add_right,
    show -2 * a t x = -a t x + -a t x by ring,Real.exp_add]
  simp only [real_inner_smul_left,real_inner_smul_right,conjugate,
    real_inner_comm (gradient (a t) x) (gradient (y t) x)]
  ring

private theorem energy_abs (a u : Point d → ℝ) (x : Point d) (b : ℝ) :
    |dot u u x - 2*u x*dot a u x + b*(u x)^2| ≤
      2*dot u u x + (dot a a x + |b|)*u x^2 := by
  have h : |2*u x*dot a u x| ≤ dot u u x + dot a a x * u x^2 := by
    rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2),dot_self,dot_self]
    have hc : |dot a u x| ≤ ‖gradient a x‖ * ‖gradient u x‖ := abs_real_inner_le_norm _ _
    refine (mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ 2*|u x|)).trans ?_
    have hh := sq_nonneg (‖gradient u x‖ - ‖gradient a x‖ * |u x|)
    nlinarith only [hh,show ‖gradient a x‖^2 * |u x|^2 = ‖gradient a x‖^2 * u x^2 by rw [sq_abs]]
  have hn : 0 ≤ dot u u x := by rw [dot_self]; positivity
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul b,abs_of_nonneg (sq_nonneg (u x))]
  linarith only [(abs_sub (dot u u x) (2*u x*dot a u x)).trans
    (add_le_add (le_of_eq (abs_of_nonneg hn)) h)]

namespace SpatialBounds

variable {W : Set (Point d)} {F : D.SpatialWeight W} (B : SpatialBounds F)

/-- Coefficient for the endpoint estimate. -/
def decay (L : ℝ) := bound L 3 * (6 + L^2 * B.M)

theorem energy_decay_point (hL : B.threshold ≤ L) (hs : l^4+l^8 ≤ s)
    (hy : Regular (Ioo 0 l) y) (ht : t ∈ Ioo 0 l) {x : Point d} (hx : x ∈ closure D.carrier) :
    let a := phase F.f L s l
    q s l t * |energy (conjugate a y t) (potential a t) x| ≤
      B.decay L * (‖gradient (y t) x‖^2 + y t x ^ 2) := by
  let a := phase F.f L s l
  let w := weight F.f L s l t x
  let P := ‖gradient (y t) x‖^2 + y t x ^ 2
  have hp : 0 ≤ P := by unfold P; positivity
  have h₀ := B.threshold_large hL
  have hM := zero_le_one.trans B.large
  have hη : F.f x ∈ Icc 0 1 := ⟨F.toDefining.nonneg hx,F.upper _ hx⟩
  have hq := one_le_q hs ht
  have hq₀ := zero_le_one.trans hq
  have hw : q s l t ≤ w := (X_bounds h₀ hq₀ hη).1
  have hw₁ := hq.trans hw
  have hw₀ := hq₀.trans hw
  have hdt : |dt a t x| ≤ 4 * w^2 := by
    unfold a
    rw [phase_time F.smooth L s ht]
    exact (weighted_time_bounds h₀ hη hs ht).2.1
  have hda : dot (a t) (a t) x ≤ L^2 * w^2 * B.M := by
    have he : dot (a t) (a t) x = L^2*w^2*dot F.f F.f x := by
      unfold a dot
      rw [phase_grad F.smooth,real_inner_smul_left,real_inner_smul_right]
      unfold w
      ring
    rw [he]
    exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (B.bounds x hx).slope) (by positivity)
  have hsum : 2*dot (y t) (y t) x + (dot (a t) (a t) x + |dt a t x|)*(y t x)^2 ≤
      w^2 * (6 + L^2 * B.M) * P := by
    rw [dot_self]
    have h₁ := mul_le_mul_of_nonneg_right (add_le_add hda hdt) (sq_nonneg (y t x))
    have h₂ := le_mul_of_one_le_left (sq_nonneg ‖gradient (y t) x‖) (one_le_pow₀ hw₁ (n := 2))
    have h₃ : 0 ≤ w^2 * (4 + L^2 * B.M) * ‖gradient (y t) x‖^2 := by positivity
    unfold P
    linarith only [h₁,h₂,h₃,mul_nonneg (sq_nonneg w) (sq_nonneg (y t x))]
  have he : Real.exp (-2 * a t x) * w^3 ≤ bound L 3 :=
    (mass_bounds h₀ hq₀ hη).2
  change q s l t * |energy (conjugate a y t) (potential a t) x| ≤ _
  rw [energy_eq (phase_regular F.smooth L s l) hy ht,abs_mul,abs_of_pos (Real.exp_pos _)]
  calc
    _ ≤ w * (Real.exp (-2*a t x) * (w^2 * (6+L^2*B.M) * P)) :=
      mul_le_mul hw (mul_le_mul_of_nonneg_left
        ((energy_abs (a t) (y t) x (dt a t x)).trans hsum) (Real.exp_pos _).le)
        (by positivity) hw₀
    _ = Real.exp (-2*a t x) * w^3 * (6+L^2*B.M) * P := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right he (by positivity)) hp

/-- Endpoint energy for the weighted scalar field. -/
def endpoint (D : Domain d) (η : Point d → ℝ) (L s l : ℝ) (y : ℝ → Point d → ℝ) (t : ℝ) :=
  ∫ x, energy (conjugate (phase η L s l) y t) (potential (phase η L s l) t) x ∂D.bulk

theorem endpoint_bound (hL : B.threshold ≤ L) (hs : l^4+l^8 ≤ s)
    (hy : Regular (Ioo 0 l) y) (ht : t ∈ Ioo 0 l) {K : ℝ}
    (hK : (∫ x, ‖gradient (y t) x‖^2 + y t x ^ 2 ∂D.bulk) ≤ K) :
    ‖endpoint D F.f L s l y t‖ ≤ ((t * (l-t))^4 / s) * (B.decay L * K) := by
  let P := fun x => ‖gradient (y t) x‖^2 + y t x ^ 2
  have hP : Integrable P D.bulk :=
    integrable_bulk D ((((grad_smooth (hy.slice ht)).continuous.norm).pow 2).add
      ((hy.slice ht).continuous.pow 2))
  have hq := zero_lt_one.trans_le (one_le_q hs ht)
  have hM := zero_le_one.trans B.large
  have hd : 0 ≤ B.decay L := by unfold decay bound; positivity
  rw [← inv_div,← show q s l t = s / (t * (l-t))^4 from rfl,le_inv_mul_iff₀ hq,← Real.norm_of_nonneg hq.le,
    ← norm_smul,endpoint,← integral_smul]
  have hh := (hP.const_mul (B.decay L))
  refine (norm_integral_le_of_norm_le hh ?_).trans ?_
  · filter_upwards [ae_restrict_mem D.isOpen.measurableSet] with x hx
    rw [norm_smul,Real.norm_of_nonneg hq.le]
    simpa only [Real.norm_eq_abs] using B.energy_decay_point hL hs hy ht (subset_closure hx)
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hK hd

theorem endpoint_zero (hL : B.threshold ≤ L) (hs : l^4+l^8 ≤ s)
    (hy : Regular (Ioo 0 l) y) (hl : 0 < l) {K : ℝ}
    (hK : ∀ t ∈ Ioo 0 l, (∫ x, ‖gradient (y t) x‖^2 + y t x ^ 2 ∂D.bulk) ≤ K) :
    Tendsto (endpoint D F.f L s l y) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (endpoint D F.f L s l y) (𝓝[<] l) (𝓝 0) := by
  let P := fun t => ((t * (l-t))^4 / s) * (B.decay L * K)
  have hc : Continuous P := by unfold P; fun_prop
  have he (t) (ht : t ∈ Ioo 0 l) := B.endpoint_bound hL hs hy ht (hK t ht)
  constructor
  · have hp : Tendsto P (𝓝[>] 0) (𝓝 0) := by
      have h : P 0 = 0 := by simp [P]
      simpa only [h] using (hc.tendsto (0:ℝ)).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    exact squeeze_zero_norm' (eventually_of_mem (Ioo_mem_nhdsGT hl) he) hp
  · have hp : Tendsto P (𝓝[<] l) (𝓝 0) := by
      have h : P l = 0 := by simp [P]
      simpa only [h] using (hc.tendsto l).mono_left (nhdsWithin_le_nhds (s := Iio l))
    exact squeeze_zero_norm' (eventually_of_mem (Ioo_mem_nhdsLT hl) he) hp

end SpatialBounds

end NavierStokes.Observability.Heat
