module

public import NavierStokes.Stress.BoxPrimitive
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Projection and zero-mass primitive on a coordinate interval

The bump has unit integral, so subtracting the projection kills the
entire fibre integral. The primitive then vanishes on both sides of
the interval whenever the input is supported in the closed slab.
-/

@[expose] public section

namespace NavierStokes.Stress

noncomputable section

open Set MeasureTheory Smooth
open scoped ContDiff

structure BoxWindow where
  lo : ℝ
  hi : ℝ
  lt : lo < hi
  χ : Smooth ℝ
  supp : Supported (Ioo lo hi) χ
  unit : (∫ u in lo..hi, ev u χ) = 1

namespace BoxWindow

theorem exists_window {a b : ℝ} (hab : a < b) : ∃ w : BoxWindow, w.lo = a ∧ w.hi = b := by
  obtain ⟨c, hac, hcb⟩ := exists_between hab
  have hc : c ∈ Ioo a b := ⟨hac, hcb⟩
  obtain ⟨f, sf, _, df, rf, hfc⟩ :=
    exists_contDiff_tsupport_subset (n := ⊤) (isOpen_Ioo.mem_nhds hc)
  let m : ℝ := ∫ u in a..b, f u
  have hm : 0 < m := by
    apply intervalIntegral.integral_pos hab df.continuous.continuousOn
    · exact fun x _ => (rf (Set.mem_range_self x)).1
    · exact ⟨c, ⟨hac.le, hcb.le⟩, hfc.symm ▸ zero_lt_one⟩
  let χ : Smooth ℝ := ⟨fun u => m⁻¹ * f u, contDiff_const.mul df⟩
  have sχ : Supported (Ioo a b) χ :=
    (tsupport_mul_subset_right (f := fun _ => m⁻¹) (g := f)).trans sf
  have hχ : (∫ u in a..b, ev u χ) = 1 := by
    change (∫ u in a..b, m⁻¹ * f u) = 1
    rw [intervalIntegral.integral_const_mul]
    exact inv_mul_cancel₀ hm.ne'
  exact ⟨⟨a, b, hab, χ, sχ, hχ⟩, rfl, rfl⟩

end BoxWindow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace BoxAxis

variable (p : BoxAxis E) (w : BoxWindow)

/-- Smooth lift of the normalized one-dimensional bump. -/
def bump : Smooth E := ⟨w.χ.val ∘ p.coord, (regular w.χ).comp p.coord.contDiff⟩

@[simp] theorem ev_bump (x : E) : ev x (p.bump w) = ev (p.coord x) w.χ := rfl

def P : Smooth E →ₗ[ℝ] Smooth E where
  toFun f := p.bump w * p.mass w.lo w.hi f
  map_add' f g := by rw [map_add, mul_add]
  map_smul' r f := by
    change p.bump w * p.mass w.lo w.hi (r • f) = r • (p.bump w * p.mass w.lo w.hi f)
    rw [map_smul, mul_smul_comm]

def T : Smooth E →ₗ[ℝ] Smooth E :=
  (p.primitive w.lo).comp (LinearMap.id - p.P w)

theorem P_apply (f : Smooth E) : p.P w f = p.bump w * p.mass w.lo w.hi f := rfl

theorem T_apply (f : Smooth E) : p.T w f = p.primitive w.lo (f - p.P w f) := rfl

theorem ev_P (x : E) (f : Smooth E) :
    ev x (p.P w f) = ev (p.coord x) w.χ * ev x (p.mass w.lo w.hi f) := rfl

theorem ev_T (x : E) (f : Smooth E) :
    ev x (p.T w f) =
      ∫ u in w.lo..p.coord x, ev (p.replace x u) (f - p.P w f) := rfl

theorem D_T (f : Smooth E) : D p.vec (p.T w f) = f - p.P w f :=
  p.D_primitive w.lo _

theorem mass_P (f : Smooth E) :
    p.mass w.lo w.hi (p.P w f) = p.mass w.lo w.hi f := by
  apply Smooth.ext
  intro x
  rw [ev_mass]
  simp only [ev_P, coord_replace, mass_replace, intervalIntegral.integral_mul_const, w.unit, one_mul]

theorem P_P (f : Smooth E) : p.P w (p.P w f) = p.P w f := by
  rw [P_apply, mass_P, ← P_apply]

theorem mass_sub_P (f : Smooth E) : p.mass w.lo w.hi (f - p.P w f) = 0 := by
  rw [map_sub, mass_P, sub_self]

theorem T_P (f : Smooth E) : p.T w (p.P w f) = 0 := by
  rw [T_apply, P_P, sub_self, map_zero]

theorem P_off {x : E} (hx : p.coord x ∉ Ioo w.lo w.hi) (f : Smooth E) :
    ev x (p.P w f) = 0 := by rw [ev_P, w.supp.off _ hx, zero_mul]

/-- Vanishing at or beyond either endpoint. No boundary condition at
the endpoints of the slab is required of the input. -/
theorem T_off {x : E} (hx : p.coord x ∉ Ioo w.lo w.hi) (f : Smooth E)
    (hf : ∀ u, u ∉ Icc w.lo w.hi → ev (p.replace x u) f = 0) :
    ev x (p.T w f) = 0 := by
  let F := fun u => ev (p.replace x u) (f - p.P w f)
  have hz (u : ℝ) (hu : u ∉ Icc w.lo w.hi) : F u = 0 := by
    have h : p.coord (p.replace x u) ∉ Ioo w.lo w.hi := by
      rw [coord_replace]
      exact fun h => hu (Ioo_subset_Icc_self h)
    unfold F
    rw [map_sub, hf u hu, p.P_off w h f, sub_zero]
  have vanish (s t : ℝ) (hle : s ≤ t) (h : ∀ u ∈ Ioo s t, u ∉ Icc w.lo w.hi) :
      (∫ u in s..t, F u) = 0 := by
    rw [intervalIntegral.integral_congr_Ioo_of_le (g := fun _ => 0) hle
      (fun u hu => hz u (h u hu)), intervalIntegral.integral_zero]
  change (∫ u in w.lo..p.coord x, F u) = 0
  by_cases left : p.coord x ≤ w.lo
  · rw [intervalIntegral.integral_symm, vanish _ _ left, neg_zero]
    exact fun u hu h => (hu.2.not_ge h.1)
  have right : w.hi ≤ p.coord x := le_of_not_gt fun h => hx ⟨lt_of_not_ge left, h⟩
  have full : (∫ u in w.lo..w.hi, F u) = 0 := by
    change ev x (p.mass w.lo w.hi (f - p.P w f)) = 0
    rw [mass_sub_P, map_zero]
  have int (a b) : IntervalIntegrable F volume a b := p.fibre_int _ _ a b
  rw [← intervalIntegral.integral_add_adjacent_intervals (int w.lo w.hi) (int w.hi (p.coord x)),
    full, zero_add, vanish _ _ right]
  exact fun u hu h => hu.1.not_ge h.2

end BoxAxis
end
end NavierStokes.Stress
