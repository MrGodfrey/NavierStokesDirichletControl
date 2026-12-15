module

public import NavierStokes.Layers.CollarLift
public import NavierStokes.Spaces.HighWallBound

/-! # Smooth coefficients for estimates in terms of tangential jets -/

@[expose] public section
noncomputable section

open Set Filter
open scoped RealInnerProductSpace ContDiff Topology

namespace NavierStokes.Domain.TubeWidth

variable {d : ℕ} {D : Domain d} (T : D.TubeWidth) {x : Point d}

theorem foot_smoothOn : ContDiffOn ℝ ∞ T.foot T.tube :=
  fun _ hx => (T.foot_smooth hx).contDiffWithinAt

theorem foot_closure : MapsTo T.foot T.tube (closure D.carrier) :=
  fun _ hx => frontier_subset_closure (T.foot_mem hx)

theorem foot_expand (hx : x ∈ T.tube) (v : Point d) :
    ∑ i, fderiv ℝ T.foot x v i • D.wallAxis i (T.foot x) = fderiv ℝ T.foot x v := by
  let w := fderiv ℝ T.foot x v
  have h : ⟪T.inward x,w⟫ = 0 := T.foot_tangent hx v
  rw [inward,inner_neg_left,neg_eq_zero] at h
  have hp : wallProjection (D.normalExtension (T.foot x)) w = w := by
    rw [wallProjection_apply,h,zero_smul,sub_zero]
  have ha (i : Fin d) : D.wallAxis i (T.foot x) =
      wallProjection (D.normalExtension (T.foot x)) (axis i) := by
    simp [wallAxis,wallProjection_apply,axis,EuclideanSpace.inner_single_right]
  simp_rw [ha,← map_smul]
  rw [← map_sum,sum_axis]
  exact hp

theorem foot_comp_deriv {f : Point d → ℝ} (hf : ContDiffOn ℝ ∞ f (closure D.carrier))
    (hx : x ∈ T.tube) (v : Point d) :
    fderiv ℝ (f ∘ T.foot) x v =
      ∑ i, (fderiv ℝ T.foot x v i) * D.wallDiff i f (T.foot x) := by
  have h := (hf.differentiableOn (by simp) _ (T.foot_closure hx)).hasFDerivWithinAt
    |>.comp_hasFDerivAt x ((T.foot_smooth hx).differentiableAt (by simp)).hasFDerivAt
      ((T.isOpen_tube.eventually_mem hx).mono fun _ hz => T.foot_closure hz)
  rw [h.fderiv,ContinuousLinearMap.comp_apply]
  conv_lhs => rw [← T.foot_expand hx v]
  simp [map_sum,wallDiff]

structure Weight (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  val : Point d → E
  smooth : ∀ x ∈ T.tube, ContDiffAt ℝ ∞ val x
  zero : ∀ x ∉ T.core, val x = 0

namespace Weight

variable {T} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (A : T.Weight E) {f : Point d → ℝ}

theorem vanish (hx : x ∉ T.core) : A.val =ᶠ[𝓝 x] fun _ => 0 :=
  (T.core_compact.isClosed.isOpen_compl.eventually_mem hx).mono fun z hz => A.zero z hz

theorem global : ContDiff ℝ ∞ A.val := by
  apply contDiff_iff_contDiffAt.mpr
  intro z
  by_cases hz : z ∈ T.core
  · exact A.smooth z (T.core_subset hz)
  exact contDiffAt_const.congr_of_eventuallyEq (A.vanish hz)

def pull (f : Point d → ℝ) (x : Point d) := f (T.foot x) • A.val x

theorem pull_zero (f : Point d → ℝ) (hx : x ∉ T.core) : A.pull f x = 0 := by
  rw [pull,A.zero _ hx,smul_zero]

theorem pull_smooth (hf : ContDiffOn ℝ ∞ f (closure D.carrier)) :
    ContDiff ℝ ∞ (A.pull f) := by
  apply contDiff_iff_contDiffAt.mpr
  intro z
  by_cases hz : z ∈ T.core
  · have h := T.core_subset hz
    exact ((hf.comp T.foot_smoothOn T.foot_closure).contDiffAt (T.isOpen_tube.mem_nhds h)).smul
      (A.smooth z h)
  apply (contDiffAt_const (c := (0:E))).congr_of_eventuallyEq
  exact (T.core_compact.isClosed.isOpen_compl.eventually_mem hz).mono fun _ h => A.pull_zero f h

def grad : T.Weight (Point d →L[ℝ] E) where
  val := fderiv ℝ A.val
  smooth x hx := (A.smooth _ hx).fderiv_right (by simp)
  zero x hx := by rw [(A.vanish hx).fderiv_eq,fderiv_fun_const,Pi.zero_apply]

def tang (i : Fin d) : T.Weight (Point d →L[ℝ] E) where
  val x := (EuclideanSpace.proj (𝕜 := ℝ) i ∘L fderiv ℝ T.foot x).smulRight (A.val x)
  smooth x hx :=
    ((contDiffAt_const (c := EuclideanSpace.proj (𝕜 := ℝ) i)).clm_comp
      ((T.foot_smooth hx).fderiv_right (by simp))).smulRight (A.smooth x hx)
  zero x hx := by
    rw [A.zero _ hx]
    apply ContinuousLinearMap.ext
    intro v
    simp

theorem pull_deriv (hf : ContDiffOn ℝ ∞ f (closure D.carrier)) :
    fderiv ℝ (A.pull f) = A.grad.pull f +
      (fun z => ∑ i, (A.tang i).pull (D.wallDiff i f) z) := by
  funext z
  rw [Pi.add_apply]
  by_cases hz : z ∈ T.tube
  · have he : A.pull f = fun w => (f ∘ T.foot) w • A.val w := rfl
    have h := (hf.comp T.foot_smoothOn T.foot_closure).contDiffAt (T.isOpen_tube.mem_nhds hz)
    rw [he,fderiv_fun_smul (h.differentiableAt (by simp))
      ((A.smooth z hz).differentiableAt (by simp))]
    congr 1
    apply ContinuousLinearMap.ext
    intro v
    rw [ContinuousLinearMap.smulRight_apply,T.foot_comp_deriv hf hz,Finset.sum_smul,
      sum_apply]
    apply Finset.sum_congr rfl
    intro i _
    rw [mul_comm,mul_smul]
    rfl
  · have hn : z ∉ T.core := fun h => hz (T.core_subset h)
    have he : A.pull f =ᶠ[𝓝 z] fun _ => 0 :=
      (T.core_compact.isClosed.isOpen_compl.eventually_mem hn).mono fun _ h => A.pull_zero f h
    rw [he.fderiv_eq,fderiv_fun_const,Pi.zero_apply,A.grad.pull_zero f hn]
    simp only [pull_zero _ _ hn,Finset.sum_const_zero,add_zero]

end Weight
end NavierStokes.Domain.TubeWidth
