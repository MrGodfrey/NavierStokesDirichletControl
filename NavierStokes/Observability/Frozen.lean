module

public import NavierStokes.Observability.HeatGlobal
public import NavierStokes.Observability.SurfaceRotation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Frozen elliptic inequality with the full boundary flux

Evaluate the heat inequality on a time-independent function at the
midpoint of a fictitious interval (0,2). The time derivative of the
phase vanishes there. The time derivative of the potential contributes
with the favorable sign. No boundary condition is imposed at this step.
-/

@[expose] public section

open Set MeasureTheory Filter InnerProductSpace
open scoped ContDiff Topology RealInnerProductSpace

noncomputable section

namespace NavierStokes.Observability.Heat

variable {d : ℕ} {D : Domain d}

variable {W : Set (Point d)} {F : D.SpatialWeight W} {p η : Point d → ℝ}
    {L r : ℝ}

/-- Conjugated pressure at the midpoint. -/
def frozenU (η : Point d → ℝ) (L r : ℝ) (p : Point d → ℝ) :=
  conjugate (phase η L r 2) (fun _ => p) 1

/-- The unmodified flux at zero time derivative. -/
def frozenFlux (η : Point d → ℝ) (δ L r : ℝ) (p : Point d → ℝ) :=
  let a := phase η L r 2
  flux (frozenU η L r p) 0 (a 1) (potential a 1) (shifted η δ L r 2 1)

theorem midpoint : (1:ℝ) ∈ Ioo 0 2 := by constructor <;> norm_num

theorem q_mid (r : ℝ) : q r 2 1 = r := by norm_num [q]

theorem phase_mid (η : Point d → ℝ) (L r : ℝ) (x : Point d) :
    phase η L r 2 1 x = A L r (η x) := by rw [phase,q_mid]

theorem phase_mid_time (hη : ContDiff ℝ ∞ η) (L r : ℝ) (x : Point d) :
    dt (phase η L r 2) 1 x = 0 := by
  rw [phase_time hη L r midpoint]
  norm_num [q₁]

theorem potential_mid (hη : ContDiff ℝ ∞ η) (L r : ℝ) (x : Point d) :
    potential (phase η L r 2) 1 x = - ‖gradient (phase η L r 2 1) x‖^2 := by
  rw [potential,phase_mid_time hη,dot_self,zero_sub]

theorem potential_mid_time (hη : ContDiff ℝ ∞ η) (hL : 8 ≤ L) (hr : 0 ≤ r)
    {x : Point d} (hx : η x ∈ Icc 0 1) :
    0 ≤ dt (potential (phase η L r 2)) 1 x := by
  rw [potential_time hη L r midpoint]
  norm_num [q₁,q₂,q_mid]
  have hb := (β_bounds hL hx).2
  have hn : 0 ≤ numerator L (η x) := sub_nonneg.mpr
    (hb.trans (by linarith [Real.exp_pos (9 * L),exp_gap hL]))
  positivity

theorem static_time (hp : ContDiff ℝ ∞ p) (x : Point d) :
    dt (fun _ => p) 1 x = 0 :=
  ((spatial_regular hp 2).time midpoint x).unique (hasDerivAt_const _ _)

theorem frozen_time (hη : ContDiff ℝ ∞ η) (hp : ContDiff ℝ ∞ p) (L r : ℝ) :
    dt (conjugate (phase η L r 2) (fun _ => p)) 1 = 0 := by
  funext x
  rw [conjugate_time (phase_regular hη L r 2) (spatial_regular hp 2) midpoint,
    static_time hp,phase_mid_time hη]
  simp

theorem frozenFlux_smooth (hη : ContDiff ℝ ∞ η) (hp : ContDiff ℝ ∞ p) (δ L r : ℝ) :
    ContDiff ℝ ∞ (frozenFlux η δ L r p) := by
  have ha := phase_regular hη L r 2
  exact flux_smooth ((ha.conjugate (spatial_regular hp 2)).slice midpoint)
    contDiff_const (ha.slice midpoint) (ha.potential.slice midpoint)
    ((shifted_regular hη δ L r 2).slice midpoint)

/-- Weighted gradient square for the elliptic estimate. -/
def pressGrad (η : Point d → ℝ) (L r : ℝ) (p : Point d → ℝ) (x : Point d) :=
  Real.exp (-2 * A L r (η x)) * ‖gradient p x‖ ^ 2

/-- Weighted residual for the elliptic estimate. -/
def pressSource (η : Point d → ℝ) (L r : ℝ) (p : Point d → ℝ) (x : Point d) :=
  Real.exp (-2 * A L r (η x)) * (lap p x)^2

/-- Local zeroth-order term for the pressure. -/
def pressMass (η : Point d → ℝ) (L r : ℝ) (p : Point d → ℝ) (x : Point d) :=
  massWeight L r (η x) * p x ^ 2

theorem pressGrad_le (hL : 8 ≤ L) (hr : 0 ≤ r) {x : Point d}
    (hx : η x ∈ Icc 0 1) (p : Point d → ℝ) :
    r * pressGrad η L r p x ≤ original η L r 2 (fun _ => p) 1 x := by
  have h₁ : 1 ≤ L := by linarith
  have hw := (X_bounds hL hr hx).1
  have hw₀ := hr.trans hw
  have hs := hw.trans (le_mul_of_one_le_left hw₀ (one_le_pow₀ h₁ (n := 2)))
  rw [pressGrad,mul_left_comm,original,density,phase_mid,weight,q_mid]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  exact (mul_le_mul_of_nonneg_right hs (sq_nonneg _)).trans
    ((le_add_of_nonneg_left (by positivity)).trans (le_add_of_nonneg_right (by positivity)))

namespace SpatialBounds

variable (B : SpatialBounds F)

theorem scaledMass_mid (L r : ℝ) (p : Point d → ℝ) :
    B.scaledMass (frozenU F.f L r p) L r 2 1 =
      fun x => B.m^2 * L^4 * pressMass F.f L r p x := by
  funext x
  simp only [scaledMass,pressMass,weight,q_mid,frozenU,conjugate,phase_mid,massWeight,mul_pow,
    sq (Real.exp _),← Real.exp_add]
  rw [show -A L r (F.f x) + -A L r (F.f x) = -2 * A L r (F.f x) by ring]
  ring

theorem frozen_pointwise (hL : B.threshold ≤ L) (hr : 2^4+2^8 ≤ r)
    (hp : ContDiff ℝ ∞ p) {x : Point d} (hx : x ∈ closure D.carrier) :
    r * pressGrad F.f L r p x + B.comparison * div (frozenFlux F.f B.δ L r p) x ≤
      B.comparison * (pressSource F.f L r p x +
        2 * W.indicator (fun y => B.m^2 * L^4 * pressMass F.f L r p y) x) := by
  have hη := F.smooth
  have hy := spatial_regular hp 2
  have ha := phase_regular hη L r 2
  have hl := B.threshold_large hL
  have hn : 0 ≤ r := by linarith
  have hw : F.f x ∈ Icc 0 1 := ⟨F.toDefining.nonneg hx,F.upper _ hx⟩
  have hg := gain_pointwise ((ha.conjugate hy).slice midpoint)
    ((ha.conjugate hy).time_smooth.slice midpoint) (ha.slice midpoint)
    (ha.potential.slice midpoint) ((shifted_regular hη B.δ L r 2).slice midpoint)
    (dt (potential (phase F.f L r 2)) 1) x
  rw [conjugate_op ha hy midpoint,static_time hp,zero_sub,mul_pow,neg_sq,
    sq (Real.exp _),← Real.exp_add,phase_mid,
    show -A L r (F.f x) + -A L r (F.f x) = -2 * A L r (F.f x) by ring,
    frozen_time hη hp] at hg
  have hchange : 0 ≤ changeEnergy (frozenU F.f L r p) 0 (potential (phase F.f L r 2) 1)
      (dt (potential (phase F.f L r 2)) 1) x := by
    have h := potential_mid_time hη hl hn hw
    simpa only [changeEnergy,dot,inner_gradient_left,fderiv_zero,zero_apply,
      Pi.zero_apply,mul_zero,zero_add,add_zero] using
      mul_nonneg h (sq_nonneg (frozenU F.f L r p x))
  have he := B.lower hL hr midpoint (frozenU F.f L r p) 0 hx
  rw [B.scaledMass_mid] at he
  have hf := B.original_le hL hr hy midpoint hx
  dsimp only at hf he
  rw [frozen_time hη hp] at hf
  have ht := (pressGrad_le hl hn hw p).trans hf
  change _ ≤ B.comparison * B.target (frozenU F.f L r p) 0 L r 2 1 x at ht
  unfold frozenFlux pressSource
  dsimp only
  unfold frozenU at *
  linarith only [ht,mul_le_mul_of_nonneg_left he B.comparison_pos.le,
    mul_le_mul_of_nonneg_left hg B.comparison_pos.le,mul_nonneg B.comparison_pos.le hchange]

end SpatialBounds

end NavierStokes.Observability.Heat
