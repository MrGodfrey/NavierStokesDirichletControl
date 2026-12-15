module

public import NavierStokes.Stress.DirectionalRunge
import Mathlib.Tactic.Ring

/-! # Normal moment of the Neumann trace for a directional source -/

@[expose] public section

open Set Filter Topology MeasureTheory TopologicalSpace
open scoped ContDiff RealInnerProductSpace Distributions BoundedContinuousFunction

noncomputable section

namespace NavierStokes.Domain

variable {d : ℕ} [NeZero d] (D : Domain d)

def jetArea : Measure (↥(frontier D.carrier)) := D.surface.comap Subtype.val

instance jetArea_finite : IsFiniteMeasure D.jetArea where
  measure_univ_lt_top := by
    rw [jetArea, comap_subtype_coe_apply isClosed_frontier.measurableSet]
    exact measure_lt_top _ _

omit [NeZero d] in
theorem jetArea_integral (f : Point d → ℝ) :
    (∫ x, f x.val ∂D.jetArea) = ∫ x, f x ∂D.surface := by
  rw [jetArea, integral_subtype_comap isClosed_frontier.measurableSet,
    Measure.restrict_eq_self_of_ae_mem D.ae_boundary]

variable (k : ℕ) (v : Point d)

def normalConstraint : StrongDual ℝ (D.WallJetSpace k) := by
  let i : High.Words d k := ⟨[],by simp⟩
  let f := fun (u : D.WallJetSpace k) (x : frontier D.carrier) =>
    u i x * ⟪D.normal x.val,v⟫
  have hi (u) : Integrable (f u) D.jetArea := by
    have : CompactSpace (frontier D.carrier) := isCompact_iff_compactSpace.mp D.compact_boundary
    exact ((u i).continuous.mul (D.normal_continuousOn.domRestrict.inner
      (𝕜 := ℝ) continuous_const)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  let L : D.WallJetSpace k →ₗ[ℝ] ℝ :=
    { toFun := fun u => ∫ x, f u x ∂D.jetArea
      map_add' := by
        intro u w
        rw [← integral_add (hi u) (hi w)]
        simp [f,add_mul]
      map_smul' := by
        intro a u
        simp [f,mul_assoc,integral_const_mul] }
  refine L.mkContinuous (‖v‖ * D.jetArea.real univ) fun u => ?_
  change ‖∫ x, f u x ∂D.jetArea‖ ≤ _
  rw [mul_comm _ ‖u‖,← mul_assoc]
  apply norm_integral_le_of_norm_le_const
  refine ae_of_all _ fun x => ?_
  change ‖u i x * ⟪D.normal x.val,v⟫‖ ≤ _
  rw [norm_mul]
  apply mul_le_mul (((u i).norm_coe_le_norm x).trans (norm_le_pi_norm u i)) _ (norm_nonneg _)
    (norm_nonneg _)
  simpa [D.normal_unit x.property] using norm_inner_le_norm (𝕜 := ℝ) (D.normal x.val) v

theorem normalConstraint_apply {f : Point d → ℝ}
    (hf : ContDiffOn ℝ ∞ f (closure D.carrier)) :
    D.normalConstraint k v (D.wallJets k f) = ∫ x, f x * ⟪D.normal x,v⟫ ∂D.surface := by
  rw [← D.jetArea_integral]
  change (∫ x, D.wallJets k f ⟨[],by simp⟩ x * ⟪D.normal x.val,v⟫ ∂D.jetArea) = _
  simp only [wallJets_apply hf,wallWord]

theorem normalConstraint_const (c : ℝ) :
    D.normalConstraint k v (D.wallJets k (fun _ => c)) = 0 := by
  rw [D.normalConstraint_apply k v contDiffOn_const,Gauss.integral_direction D contDiff_const v]
  simp

theorem normalConstraint_wave (w : Point d) (H : 𝓓(D.region, ℝ)) :
    D.normalConstraint k v (D.wallTest k (D.waveSource w H)) =
      -(Area.surfaceScale d : ℝ) * ⟪w,v⟫ * ∫ x, H x := by
  let ψ := D.waveSource w H
  have ha := D.waveVelocity_potential w H
  let F := fun x : Point d => ⟪x,v⟫
  have hF : ContDiff ℝ ∞ F := contDiff_id.inner ℝ contDiff_const
  have he (x y : Point d) : fderiv ℝ F x y = ⟪y,v⟫ := by
    rw [show F = (fun x : Point d => ⟪id x,(fun _ => v) x⟫) from rfl,
      fderiv_inner_apply ℝ differentiableAt_id (differentiableAt_const _)]
    simp
  have ht := ha.solenoidal.transport hF.contDiffOn
  have hz : (∫ x, F x * ⟪D.normal x,D.waveVelocity w H x⟫ ∂D.surface) = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [D.ae_boundary] with x hx
    rw [ha.tangent x hx,mul_zero]
    rfl
  have hi : Integrable (fun x => ⟪D.testVelocity ψ x,v⟫) D.bulk :=
    integrable_on_support D.compact_closure
      ((ae_restrict_mem D.isOpen.measurableSet).mono fun _ hx => subset_closure hx)
      ((D.testVelocity_smooth ψ).continuousOn.inner (𝕜 := ℝ) continuousOn_const)
  have hj : Integrable (fun x => H x * ⟪w,v⟫) D.bulk :=
    (H.continuous.integrable_of_hasCompactSupport H.hasCompactSupport).restrict.mul_const _
  have hH : (∫ x, H x ∂D.bulk) = ∫ x, H x :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx =>
      image_eq_zero_of_notMem_tsupport (fun h => hx (H.tsupport_subset h))
  rw [hz] at ht
  simp only [he,waveVelocity,inner_add_left,real_inner_smul_left] at ht
  erw [integral_add hi hj,integral_mul_const,hH] at ht
  rw [D.wallTest_apply,D.normalConstraint_apply k v (D.testPotential_smooth ψ).1,
    Gauss.direction_closure D (D.testPotential_smooth ψ).1 v]
  simp_rw [← inner_gradientWithin_left]
  change (Area.surfaceScale d : ℝ) * (∫ x, ⟪D.testVelocity ψ x,v⟫ ∂D.bulk) = _
  rw [mul_add] at ht
  rw [eq_neg_of_add_eq_zero_left ht.symm]
  ring

end NavierStokes.Domain
