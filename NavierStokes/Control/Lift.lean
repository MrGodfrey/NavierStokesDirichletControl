module

public import NavierStokes.Control.HoldWork
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Lifting and good terminal times in the normal-trace switch

Use a piecewise affine time profile. It is continuous and Lipschitz on the
switching interval, with no jump in its distributional time derivative.
The derivative of the lift need only be paired with tests in V.
-/

@[expose] public section

open Set MeasureTheory
open scoped RealInnerProductSpace

namespace NavierStokes.Domain
noncomputable section

variable {d : ℕ} {D : Domain d} {v y : D.Velocity} {h s t : ℝ}

/-- Interpolate linearly during the ramp. At and after h keep the target. -/
def liftPath (v y : D.Velocity) (h : ℝ) : D.Path :=
  fun t => (1 - min (t/h) 1) • v + min (t/h) 1 • y

theorem continuous_liftPath (v y : D.Velocity) (h : ℝ) :
    Continuous (liftPath v y h) := by
  unfold liftPath
  fun_prop

@[simp] theorem liftPath_start (v y : D.Velocity) (h : ℝ) : liftPath v y h 0 = v := by
  simp [liftPath]

theorem liftPath_hold (v y : D.Velocity) (hh : 0 < h) (ht : h ≤ t) : liftPath v y h t = y := by
  simp [liftPath, min_eq_right ((one_le_div hh).mpr ht)]

theorem liftPath_mem {Γ : Set (Point d)} (hv : v ∈ D.V) (hy : y ∈ D.VNormal Γ)
    (h t : ℝ) : liftPath v y h t ∈ D.VNormal Γ :=
  (D.VNormalSpace Γ).add_mem
    ((D.VNormalSpace Γ).smul_mem _ (D.V_subset_VNormal Γ hv))
    ((D.VNormalSpace Γ).smul_mem _ hy)

theorem liftPath_ramp (v y : D.Velocity) (hh : 0 < h) (ht : t ≤ h) :
    liftPath v y h t = v + t • (h⁻¹ • (y-v)) := by
  rw [liftPath, min_eq_left ((div_le_one hh).mpr ht), sub_smul, one_smul, smul_sub,
    smul_sub, smul_smul, smul_smul, div_eq_mul_inv]
  abel

/-- The derivative enters the equation through the projected difference. -/
theorem liftPath_test (v y : D.Velocity) {w : D.Velocity} (hw : w ∈ D.V) (h : ℝ) :
    ⟪w, h⁻¹ • (y-v)⟫ = ⟪w, h⁻¹ • D.projectV (y-v)⟫ := by
  rw [real_inner_smul_right, real_inner_smul_right, D.projectV_pairing _ hw]

theorem projection_work (hv : v ∈ D.V) (y : D.Velocity) (hh : 0 < h) :
    (∫ _r : ℝ in Ioc 0 h, ‖h⁻¹ • D.projectV (y-v)‖) = dist v (D.projectV y) := by
  rw [D.dist_projectV hv, setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hh.le,
    sub_zero, norm_smul, norm_inv, Real.norm_of_nonneg hh.le, ← mul_assoc, mul_inv_cancel₀ hh.ne',
    one_mul, map_sub, map_sub, norm_sub_rev]

theorem WeakOn.sub_continuous {u b : D.Path} {a T : ℝ} (hu : D.WeakOn u a T)
    (hb : Continuous b) : D.WeakOn (u - b) a T := by
  intro w
  simp only [Pi.sub_apply, inner_sub_left]
  exact (hu w).sub (hb.inner continuous_const).continuousOn

/-- One-sided energy growth controlled by an integrable scalar. The
functional in the inequality can contain all lower-order work terms. -/
def Growth (u : D.Path) (T : ℝ) : Prop :=
  ∃ q : ℝ → ℝ, Integrable q (timeMeasure 0 T) ∧
    (∀ t ∈ Icc 0 T, ‖u t‖^2 ≤ ‖u 0‖^2 + ∫ r in Ioc 0 t, q r) ∧
    ∀ᵐ a ∂timeMeasure 0 T, ∀ t ∈ Icc a T, ‖u t‖^2 ≤ ‖u a‖^2 + ∫ r in Ioc a t, q r

theorem Growth.strong_ae {u b : D.Path} {T : ℝ} (hg : Growth (u-b) T)
    (hw : D.WeakOn u 0 T) (hb : Continuous b) :
    ∀ᵐ r ∂timeMeasure 0 T, ContinuousWithinAt u (Icc 0 T) r := by
  obtain ⟨q,hq,hi,hl⟩ := hg
  have hc := Energy.strong_ae (hw.sub_continuous hb) 1 hq
    (by simpa only [one_mul] using hi) (by simpa only [one_mul] using hl)
  filter_upwards [hc] with r hr
  simpa only [sub_add_cancel] using hr.add (hb.continuousWithinAt (x := r) (s := Icc 0 T))

variable {Γ : Set (Point d)} {u : D.Path} {c : ℝ → D.Wall ℝ} {z : ℝ → D.VGraph}

/-- Stop an actual controlled trajectory at any good time in the hold.
This retains the original pressure by restriction to the shorter cylinder. -/
theorem NormalControlled.hold_stop (hu : D.NormalControlled Γ v c u 0 (h+s))
    (hh : 0 < h) (ht : t ∈ Ioo (s/2) s) (ht' : 0 < t)
    (hc : ContinuousWithinAt u (Icc 0 (h+s)) (h+t))
    (hz : D.VEmbed (z (h+t)) = (u - liftPath v y h) (h+t)) :
    D.NormalReach Γ (h+t) v (u (h+t)) ∧ u (h+t) - y ∈ D.V ∧
      D.VNorm (u (h+t)-y) = ‖z (h+t)‖ := by
  have hle := add_le_add_right ht.2.le h
  rw [Pi.sub_apply, liftPath_hold _ _ hh (le_add_of_nonneg_right ht'.le)] at hz
  refine ⟨⟨c,u,hu.shorten hle,hc.mono (Icc_subset_Icc le_rfl hle),rfl⟩,?_⟩
  rw [← hz]
  exact ⟨D.VEmbed_mem _, D.VNorm_embed _⟩

end
end NavierStokes.Domain
