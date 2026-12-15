module

public import NavierStokes.Spaces.ExtensionNormal
public import NavierStokes.Spaces.ExtensionProduct

/-!
# Normal scalar traces and their vector lifts

The lift starts with an H¹ extension of a scalar trace. It controls
the full H¹ norm and preserves the wall support. It does not impose
solenoidality on the lifted field.
-/

@[expose] public section

open Set Filter MeasureTheory
open scoped RealInnerProductSpace

noncomputable section

namespace NavierStokes.Domain

variable {d : ℕ} (D : Domain d)

def normalMultiplier : Multiplier d ℝ (Point d) :=
  let B := (ContinuousLinearMap.lsmul ℝ ℝ (E := Point d)).flip
  ⟨B ∘ D.normalExtension,B.contDiff.comp D.normalExtension_smooth,
    D.normalExtension_compact.comp_left (map_zero B)⟩

def componentMultiplier : Multiplier d (Point d) ℝ :=
  let B : Point d →L[ℝ] Point d →L[ℝ] ℝ := innerSL ℝ
  ⟨B ∘ D.normalExtension,B.contDiff.comp D.normalExtension_smooth,
    D.normalExtension_compact.comp_left (map_zero B)⟩

def normalWall : D.Wall ℝ →L[ℝ] D.Wall (Point d) := D.normalMultiplier.act D.surface

def componentWall : D.Wall (Point d) →L[ℝ] D.Wall ℝ := D.componentMultiplier.act D.surface

theorem normalWall_ae (a : D.Wall ℝ) :
    ⇑(D.normalWall a) =ᵐ[D.surface] fun x => a x • D.normal x := by
  refine (D.normalMultiplier.act_ae a).trans ?_
  filter_upwards [D.ae_boundary] with x hx
  change a x • D.normalExtension x = _
  rw [D.normalExtension_eq hx]

theorem componentWall_ae (h : D.Wall (Point d)) :
    ⇑(D.componentWall h) =ᵐ[D.surface] fun x => ⟪h x,D.normal x⟫ := by
  refine (D.componentMultiplier.act_ae h).trans ?_
  filter_upwards [D.ae_boundary] with x hx
  change ⟪D.normalExtension x,h x⟫ = _
  rw [D.normalExtension_eq hx,real_inner_comm]

@[simp] theorem component_normalWall (a : D.Wall ℝ) :
    D.componentWall (D.normalWall a) = a := by
  apply Lp.ext
  filter_upwards [D.componentWall_ae (D.normalWall a),D.normalWall_ae a,D.ae_boundary]
    with x hx hy hz
  rw [hx,hy,real_inner_smul_left,real_inner_self_eq_norm_sq,D.normal_unit hz,one_pow,mul_one]

@[simp] theorem norm_normalWall (a : D.Wall ℝ) : ‖D.normalWall a‖ = ‖a‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),l2_norm_sq,l2_norm_sq]
  apply integral_congr_ae
  filter_upwards [D.normalWall_ae a,D.ae_boundary] with x hx hz
  rw [hx,norm_smul,D.normal_unit hz,mul_one]

theorem normalWall_normal (a : D.Wall ℝ) :
    ∀ᵐ x ∂D.surface, D.normalWall a x = ⟪D.normalWall a x,D.normal x⟫ • D.normal x := by
  filter_upwards [D.normalWall_ae a,D.componentWall_ae (D.normalWall a)] with x hx hy
  rw [← hy,D.component_normalWall,hx]

variable {D} {Γ : Set (Point d)}

theorem OffPatchZero.normalWall {a : D.Wall ℝ} (ha : D.OffPatchZero Γ a) :
    D.OffPatchZero Γ (D.normalWall a) := by
  filter_upwards [D.normalWall_ae a,ha] with x hx hy
  intro hz
  rw [hx,hy hz,zero_smul]

theorem OffPatchZero.componentWall {h : D.Wall (Point d)} (hh : D.OffPatchZero Γ h) :
    D.OffPatchZero Γ (D.componentWall h) := by
  filter_upwards [D.componentWall_ae h,hh] with x hx hy
  intro hz
  rw [hx,hy hz,inner_zero_left]

theorem mem_VNormal_iff_scalar {v : D.Velocity} :
    v ∈ D.VNormal Γ ↔ D.DivFree v ∧ ∃ a : D.Wall ℝ,
      D.HasTrace v (D.normalWall a) ∧ D.OffPatchZero Γ a := by
  constructor
  · rintro ⟨hd,h,hh,ho,hn⟩
    have he : D.normalWall (D.componentWall h) = h := by
      apply Lp.ext
      filter_upwards [D.normalWall_ae (D.componentWall h),D.componentWall_ae h,hn]
        with x hx hy hz
      rw [hx,hy,← hz]
    exact ⟨hd,D.componentWall h,he.symm ▸ hh,ho.componentWall⟩
  · rintro ⟨hd,a,hh,ho⟩
    exact ⟨hd,D.normalWall a,hh,ho.normalWall,D.normalWall_normal a⟩

variable [NeZero d] (D)

def normalLift : D.gradientGraph ℝ →L[ℝ] D.gradientGraph (Point d) :=
  D.normalMultiplier.onH1 D

def normalComponent : D.gradientGraph (Point d) →L[ℝ] D.gradientGraph ℝ :=
  D.componentMultiplier.onH1 D

theorem normalLift_trace (z : D.gradientGraph ℝ) :
    D.traceMap (Point d) (D.normalLift z) = D.normalWall (D.traceMap ℝ z) :=
  D.normalMultiplier.traceMap_eq z

theorem normalComponent_trace (z : D.gradientGraph (Point d)) :
    D.traceMap ℝ (D.normalComponent z) = D.componentWall (D.traceMap (Point d) z) :=
  D.componentMultiplier.traceMap_eq z

theorem normalLift_ae (z : D.gradientGraph ℝ) :
    ⇑(D.normalLift z).val.fst =ᵐ[D.bulk] fun x => z.val.fst x • D.normalExtension x :=
  D.normalMultiplier.onH1_ae z

theorem normalLift_bound (z : D.gradientGraph ℝ) :
    ‖D.normalLift z‖ ≤ ‖D.normalLift‖ * ‖z‖ := D.normalLift.le_opNorm z

/-- A normal vector datum admits an H¹ lift exactly when its scalar
coefficient admits one. This does not assert existence for arbitrary
L² wall data. -/
theorem normalWall_mem_range_iff (a : D.Wall ℝ) :
    D.normalWall a ∈ range (D.traceMap (Point d)) ↔ a ∈ range (D.traceMap ℝ) := by
  constructor
  · rintro ⟨z,hz⟩
    exact ⟨D.normalComponent z,by rw [D.normalComponent_trace,hz,D.component_normalWall]⟩
  · rintro ⟨z,hz⟩
    exact ⟨D.normalLift z,by rw [D.normalLift_trace,hz]⟩

theorem scalarTrace_lift {u : D.Bulk ℝ} {g : D.Derivs ℝ} {a : D.Wall ℝ}
    (hg : D.HasGrad u g) (ha : D.HasTrace u a) :
    ∃ z : D.gradientGraph (Point d), D.HasTrace z.val.fst (D.normalWall a) ∧
      ‖z‖ ≤ ‖D.normalLift‖ * ‖(WithLp.toLp 2 (u,g) : D.Jet ℝ)‖ := by
  let w : D.gradientGraph ℝ := ⟨WithLp.toLp 2 (u,g),hg⟩
  refine ⟨D.normalLift w,?_,D.normalLift_bound w⟩
  apply (hasTrace_iff_traceMap _).mpr
  rw [D.normalLift_trace,(hasTrace_iff_traceMap w).mp ha]

end NavierStokes.Domain
