module

public import NavierStokes.NormalOuter.Window
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A matrix primitive from half-period antisymmetry alone -/

@[expose] public section
noncomputable section

open Set Filter
open scoped ContDiff Topology RealInnerProductSpace

namespace NavierStokes.NormalOuter

open Domain NormalWave Linear

variable {d : ℕ} {D : Domain d} {J : Set ℝ} {k : ℕ} {B M δ : ℝ}
  {U V : SpaceTime d → Point d} {A L W H : ℝ → SpaceTime d → Point d}
  {πA πL πW q : ℝ → SpaceTime d → ℝ}

open Real

def oscillating (δ : ℝ) (A : ℝ → SpaceTime d → Point d) (t : ℝ) :=
  fderiv ℝ (sectionAt (run δ A) t)

def multiplier (δ : ℝ) (A : ℝ → SpaceTime d → Point d) (t : ℝ) (x : Point d) :=
  (-(2*δ)⁻¹) • window (π*δ^2) (matrix (run δ A)) (t,x)

variable {x : Point d}

theorem multiplier_smooth (hs : ContDiff ℝ ∞ A.uncurry) (δ : ℝ) :
    ContDiff ℝ ∞ (multiplier δ A).uncurry :=
  (window_smooth (matrix_smooth (run_smooth hs δ)) (by positivity : 0 ≤ π*δ^2)
    ).const_smul (-(2*δ)⁻¹)

theorem oscillating_cont (hs : ContDiff ℝ ∞ A.uncurry) (δ t : ℝ) :
    Continuous (oscillating δ A t) :=
  (section_smooth (run_smooth hs δ) t).continuous_fderiv (by simp)

theorem Profile.oscillating_bound (h : Profile D J (k+2) B A)
    (δ t : ℝ) (hx : x ∈ closure D.carrier) :
    ‖oscillating δ A t x‖ ≤ B := (jet_diff (h.run_space δ t hx)).base

theorem Profile.multiplier_bound (h : Profile D J (k+2) B A)
    (hδ : 0 < δ) (t : ℝ) (hx : x ∈ closure D.carrier) :
    ‖multiplier δ A t x‖ ≤ π/2*B*δ := by
  have hb (s) : ‖matrix (run δ A) (s,x)‖ ≤ B := by
    rw [matrix_at (run_smooth h.smooth δ)]
    exact h.oscillating_bound δ s hx
  rw [multiplier,norm_smul,norm_neg,Real.norm_of_nonneg (by positivity : 0 ≤ (2*δ)⁻¹)]
  apply (mul_le_mul_of_nonneg_left (window_bound hb (by positivity) t) (by positivity)).trans_eq
  field_simp

theorem Profile.window_error (h : Profile D J (k+2) B A) (ho : Anti A)
    (hδ : 0 < δ) (t : ℝ) (hx : x ∈ closure D.carrier) :
    ‖matrix (run δ A) (t+π*δ^2,x) + matrix (run δ A) (t,x)‖ ≤ B*(π*δ^2) := by
  let θ := t/δ^2
  have he : (t+π*δ^2)/δ^2 = θ + π := by unfold θ; field_simp
  have hr (s) : matrix (run δ A) (s,x) = matrix (A (s/δ^2)) (s,x) := by
    rw [matrix_at (run_smooth h.smooth δ),matrix_at (slice_smooth h.smooth _)]
    rfl
  have hn (z) : matrix (-A θ) z = -matrix (A θ) z := by
    apply ContinuousLinearMap.ext
    intro w
    simp [matrix,fderiv_neg]
  rw [hr,hr,he,ho θ,hn,neg_add_eq_sub,← norm_neg,neg_sub]
  have hm := matrix_time (slice_smooth h.smooth θ) (h.bound θ) t (t+π*δ^2) hx
  rw [add_sub_cancel_left,Real.norm_of_nonneg (by positivity : 0 ≤ π*δ^2)] at hm
  exact hm

theorem Profile.multiplier_rate (h : Profile D J (k+2) B A) (ho : Anti A)
    (hδ : 0 < δ) (t : ℝ) (hx : x ∈ closure D.carrier) :
    ‖deriv (fun s => multiplier δ A s x) t - δ⁻¹ • oscillating δ A t x‖ ≤ π/2*B*δ := by
  let F := matrix (run δ A)
  have hs := matrix_smooth (run_smooth h.smooth δ)
  have hd := (window_rate hs.continuous (π*δ^2) t x).const_smul (-(2*δ)⁻¹)
  have he : oscillating δ A t x = F (t,x) := (matrix_at (run_smooth h.smooth δ) t x).symm
  have ht (u v : SpatialEnd d) : (-(2*δ)⁻¹) • (u-v) - δ⁻¹ • v =
      (-(2*δ)⁻¹) • (u+v) := by
    rw [show δ⁻¹ = 2*(2*δ)⁻¹ by field_simp]
    module
  unfold multiplier
  erw [hd.deriv,he,ht]
  rw [norm_smul,norm_neg,Real.norm_of_nonneg (by positivity : 0 ≤ (2*δ)⁻¹)]
  apply (mul_le_mul_of_nonneg_left (h.window_error ho hδ t hx) (by positivity)).trans_eq
  field_simp

end NavierStokes.NormalOuter
