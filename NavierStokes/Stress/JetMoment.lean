module

public import NavierStokes.Stress.PlaneRunge
import Mathlib.Tactic.Ring

/-! # Quadratic wall moments as continuous functions of the first jet -/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ContDiff RealInnerProductSpace Distributions BoundedContinuousFunction

noncomputable section

namespace NavierStokes.Domain

variable {d : ℕ} (D : Domain d)

instance jetAreaOpenPos : (D.jetArea).IsOpenPosMeasure where
  open_pos s hs hn := by
    obtain ⟨V, ho, rfl⟩ := isOpen_induced_iff.mp hs
    obtain ⟨y, hy⟩ := hn
    rw [jetArea, comap_subtype_coe_apply isClosed_frontier.measurableSet,
      Subtype.image_preimage_coe]
    exact (show D.IsPatch (frontier D.carrier ∩ V) from
      ⟨⟨y.val, y.property, hy⟩, V, ho, rfl⟩).surface_pos.ne'

def jetGradient : D.WallJetSpace 1 →L[ℝ] C(↥(frontier D.carrier),Point d) where
  toFun u := ⟨fun x => ∑ i : Fin d, u ⟨[i],by simp⟩ x • axis i,
    continuous_finsetSum _ fun i _ => (u _).continuous.smul continuous_const⟩
  map_add' := by
    intro u w
    ext x i
    simp only [Pi.add_apply,add_apply,ContinuousMap.coe_mk,
      add_smul,Finset.sum_add_distrib,ContinuousMap.add_apply]
  map_smul' := by
    intro a u
    ext x i
    simp only [Pi.smul_apply,smul_apply,ContinuousMap.coe_mk,
      smul_eq_mul,mul_smul,← Finset.smul_sum,ContinuousMap.smul_apply,RingHom.id_apply]
  cont := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun p : D.WallJetSpace 1 × ↥(frontier D.carrier) =>
      ∑ i : Fin d, p.1 ⟨[i],by simp⟩ p.2 • (axis i : Point d))
    apply continuous_finsetSum
    intro i _
    have h : Continuous (fun p : D.WallJetSpace 1 × ↥(frontier D.carrier) =>
        (p.1 ⟨[i],by simp⟩,p.2)) := by fun_prop
    exact (continuous_eval.comp h).smul (continuous_const (y := (axis i : Point d)))

theorem jetGradient_apply (u : D.WallJetSpace 1) (x : frontier D.carrier) (i : Fin d) :
    D.jetGradient u x i = u ⟨[i],by simp⟩ x := by
  change (∑ j : Fin d, u ⟨[j],by simp⟩ x • axis j : Point d) i = _
  simp [WithLp.ofLp_sum, Finset.sum_apply, axis, EuclideanSpace.single, Pi.single_apply]

theorem jetGradient_const (c : ℝ) : D.jetGradient (D.wallJets 1 (fun _ => c)) = 0 := by
  ext x i
  rw [D.jetGradient_apply,wallJets_apply contDiffOn_const]
  simp [wallWord,wallDiff]

variable [NeZero d]

theorem jetGradient_test (φ : 𝓓(D.region, ℝ)) (x : frontier D.carrier) :
    D.jetGradient (D.wallTest 1 φ) x = D.testVelocity φ x := by
  apply PiLp.ext
  intro i
  rw [D.jetGradient_apply,D.wallTest_apply,wallJets_apply (D.testPotential_smooth φ).1]
  change fderivWithin ℝ _ _ x.val (D.wallAxis i x) = _
  rw [wallAxis,D.normalExtension_eq x.property,map_sub,map_smul,
    D.testPotential_normal φ x.property,smul_zero,sub_zero,← inner_gradientWithin_left]
  simp [testVelocity,axis,EuclideanSpace.inner_single_right,-inner_gradientWithin_left]

def jetMoment (v : Point d) (u : D.WallJetSpace 1) : ℝ :=
  ∫ x, ⟪D.normal x.val,v⟫ * ‖D.jetGradient u x‖ ^ 2 ∂D.jetArea

theorem jetMoment_continuous (v : Point d) : Continuous (D.jetMoment v) := by
  have : CompactSpace (frontier D.carrier) := isCompact_iff_compactSpace.mp D.compact_boundary
  have hn := D.normal_continuousOn.domRestrict.inner (𝕜 := ℝ) (continuous_const (y := v))
  refine continuous_iff_continuousAt.mpr fun u => ?_
  refine continuousAt_of_dominated (bound := fun _ => ‖v‖ * (‖D.jetGradient u‖ + 1)^2)
    ?_ ?_ (integrable_const _) ?_
  · exact Eventually.of_forall fun w =>
      (hn.mul ((D.jetGradient w).continuous.norm.pow 2)).aestronglyMeasurable
  · filter_upwards [(D.jetGradient.continuous.norm.continuousAt (x := u)).eventually
      (gt_mem_nhds (lt_add_one ‖D.jetGradient u‖))] with w hw
    refine Eventually.of_forall fun x => ?_
    rw [norm_mul,norm_pow,norm_norm]
    apply mul_le_mul _ (pow_le_pow_left₀ (norm_nonneg _)
      (((D.jetGradient w).norm_coe_le_norm x).trans hw.le) 2) (sq_nonneg _) (norm_nonneg _)
    simpa [D.normal_unit x.property] using norm_inner_le_norm (𝕜 := ℝ) (D.normal x.val) v
  · exact Eventually.of_forall fun x =>
      (continuous_const.mul (((continuous_eval_const x).comp D.jetGradient.continuous).norm.pow
        2)).continuousAt

theorem jetMoment_wave (v w : Point d) (H : 𝓓(D.region, ℝ)) (c : ℝ) :
    (Area.surfaceScale d : ℝ) * (∫ x, ⟪meanForce (D.waveVelocity w H) x,v⟫ ∂D.bulk) =
      -(1/4) * D.jetMoment v (D.wallTest 1 (D.waveSource w H) + D.wallJets 1 (fun _ => c)) := by
  rw [D.waveForce_moment w H (RigidTest.constant D v),← D.jetArea_integral,jetMoment,
    map_add,D.jetGradient_const,add_zero]
  simp_rw [D.jetGradient_test]

end NavierStokes.Domain
