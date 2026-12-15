module

public import NavierStokes.Spaces.LinearTrace

/-!
# Linear boundary classes

The off-patch condition and normal-vector identity are transported almost
everywhere on the wall. No geometric regularity of the edge of the patch
or trace uniqueness is required.
-/

@[expose] public section

open Set MeasureTheory
open scoped RealInnerProductSpace

noncomputable section

namespace NavierStokes.Domain

variable {d : ℕ} {D : Domain d} {Γ : Set (Point d)}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {a b : D.Wall E}

omit [NormedSpace ℝ E] in
theorem OffPatchZero.add (ha : D.OffPatchZero Γ a) (hb : D.OffPatchZero Γ b) :
    D.OffPatchZero Γ (a + b) := by
  filter_upwards [ha, hb, Lp.coeFn_add a b] with x hx hy hxy
  intro hΓ
  rw [hxy, Pi.add_apply, hx hΓ, hy hΓ, zero_add]

theorem OffPatchZero.smul (ha : D.OffPatchZero Γ a) (c : ℝ) :
    D.OffPatchZero Γ (c • a) := by
  filter_upwards [ha, Lp.coeFn_smul c a] with x hx hc
  intro hΓ
  rw [hc, Pi.smul_apply, hx hΓ, smul_zero]

variable (D Γ)

/-- All traces supported in the patch are allowed. -/
def VGammaSpace : Submodule ℝ D.Velocity where
  carrier := D.VGamma Γ
  zero_mem' := D.VNormal_subset_VGamma Γ (D.V_subset_VNormal Γ D.zero_mem_V)
  add_mem' := by
    rintro u v ⟨hu, a, ha, hza⟩ ⟨hv, b, hb, hzb⟩
    exact ⟨(D.solenoidal D.carrier).add_mem hu hv, a + b, ha.add hb, hza.add hzb⟩
  smul_mem' := by
    rintro c u ⟨hu, a, ha, hza⟩
    exact ⟨(D.solenoidal D.carrier).smul_mem c hu, c • a, ha.smul c, hza.smul c⟩

@[simp] theorem coe_VGammaSpace : (D.VGammaSpace Γ : Set D.Velocity) = D.VGamma Γ := rfl

/-- The trace may only point in the normal direction. -/
def VNormalSpace : Submodule ℝ D.Velocity where
  carrier := D.VNormal Γ
  zero_mem' := D.V_subset_VNormal Γ D.zero_mem_V
  add_mem' := by
    rintro u v ⟨hu, a, ha, hza, hna⟩ ⟨hv, b, hb, hzb, hnb⟩
    refine ⟨(D.solenoidal D.carrier).add_mem hu hv, a + b, ha.add hb, hza.add hzb, ?_⟩
    filter_upwards [hna, hnb, Lp.coeFn_add a b] with x hx hy hxy
    rw [hxy, Pi.add_apply, inner_add_left, add_smul]
    exact congrArg₂ (· + ·) hx hy
  smul_mem' := by
    rintro c u ⟨hu, a, ha, hza, hna⟩
    refine ⟨(D.solenoidal D.carrier).smul_mem c hu, c • a, ha.smul c, hza.smul c, ?_⟩
    filter_upwards [hna, Lp.coeFn_smul c a] with x hx hc
    rw [hc, Pi.smul_apply, real_inner_smul_left, mul_smul]
    exact congrArg (c • ·) hx

@[simp] theorem coe_VNormalSpace : (D.VNormalSpace Γ : Set D.Velocity) = D.VNormal Γ := rfl

theorem VSpace_le_VNormalSpace : D.VSpace ≤ D.VNormalSpace Γ :=
  D.V_subset_VNormal Γ

theorem VNormalSpace_le_VGammaSpace : D.VNormalSpace Γ ≤ D.VGammaSpace Γ :=
  D.VNormal_subset_VGamma Γ

/-- The space of admissible initial data is the closure of the full trace class. -/
theorem coe_closure_VGammaSpace :
    ((D.VGammaSpace Γ).topologicalClosure : Set D.Velocity) = D.L2Gamma Γ := rfl

end NavierStokes.Domain
