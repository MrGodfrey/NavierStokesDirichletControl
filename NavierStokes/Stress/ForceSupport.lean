module

public import NavierStokes.Stress.PressureMoment

/-!
# Cancellation off the compact forcing set

A symmetric Hessian makes the transport cross term a pure gradient.
The corrected forces may therefore be extended by zero to smooth fields
on the whole space, without any extension theorem for Neumann solutions.
-/

@[expose] public section

open Set Filter Topology MeasureTheory InnerProductSpace
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace NavierStokes.Domain

variable {d : ℕ} {x : Point d} {A B : Point d → Point d} {φ : Point d → ℝ}

theorem symmetric_gradient (hs : ContDiffAt ℝ ∞ φ x)
    (he : A =ᶠ[𝓝 x] gradient φ) (v w : Point d) :
    ⟪fderiv ℝ A x v,w⟫ = ⟪fderiv ℝ A x w,v⟫ := by
  have hd := (hs.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have hg : DifferentiableAt ℝ (gradient φ) x :=
    (toDual ℝ (Point d)).symm.differentiableAt.comp x hd
  have pair (a b : Point d) :
      ⟪fderiv ℝ A x a,b⟫ = fderiv ℝ (fderiv ℝ φ) x a b := by
    rw [he.fderiv_eq]
    have h := fderiv_inner_apply ℝ hg (differentiableAt_const b) a
    simp only [inner_gradient_left,fderiv_clm_apply hd (differentiableAt_const _)] at h
    simpa using h.symm
  rw [pair,pair,(hs.isSymmSndFDerivAt (by simp)).eq]

theorem crossForce_zero (ha : DifferentiableAt ℝ A x) (hb : DifferentiableAt ℝ B x)
    (sa : ∀ v w, ⟪fderiv ℝ A x v,w⟫ = ⟪fderiv ℝ A x w,v⟫)
    (sb : ∀ v w, ⟪fderiv ℝ B x v,w⟫ = ⟪fderiv ℝ B x w,v⟫) :
    crossForce A B x = 0 := by
  apply ext_inner_right ℝ
  intro w
  rw [crossForce,real_inner_smul_left,inner_sub_left,inner_add_left,inner_gradient_left,
    fderiv_inner_apply ℝ ha hb, sb, sa,real_inner_comm (A x),sub_self,mul_zero,inner_zero_left]

theorem crossForce_smooth (ha : ContDiffAt ℝ ∞ A x) (hb : ContDiffAt ℝ ∞ B x) :
    ContDiffAt ℝ ∞ (crossForce A B) x := by
  have hg : ContDiffAt ℝ ∞ (gradient (fun y => ⟪A y,B y⟫)) x :=
    (toDual ℝ (Point d)).symm.contDiff.contDiffAt.comp x
      ((ha.inner ℝ hb).fderiv_right (by simp))
  exact (contDiffAt_const (c := (1/2 : ℝ))).smul ((((hb.fderiv_right (by simp)).clm_apply ha).add
    ((ha.fderiv_right (by simp)).clm_apply hb)).sub hg)

variable (D : Domain d) (Q : Set (Point d))

def GradientOutside (A : Point d → Point d) : Prop :=
  ∃ φ : Point d → ℝ, ContDiffOn ℝ ∞ φ (closure D.carrier) ∧
    EqOn A (gradientWithin φ (closure D.carrier)) (closure D.carrier \ Q)

variable {D Q}

theorem IsPotential.gradientOutside (h : D.IsPotential Q A) : D.GradientOutside Q A :=
  h.potential

theorem GradientOutside.symm (h : D.GradientOutside Q A) (hc : IsClosed Q)
    (hx : x ∈ D.carrier) (hxq : x ∉ Q) (v w : Point d) :
    ⟪fderiv ℝ A x v,w⟫ = ⟪fderiv ℝ A x w,v⟫ := by
  obtain ⟨φ,hφ,he⟩ := h
  apply symmetric_gradient ((hφ.mono subset_closure).contDiffAt (D.isOpen.mem_nhds hx)) _ v w
  filter_upwards [D.isOpen.mem_nhds hx,hc.isOpen_compl.mem_nhds hxq] with y hy hz
  rw [he ⟨subset_closure hy,hz⟩,gradientWithin,gradient,
    fderivWithin_of_mem_nhds (mem_of_superset (D.isOpen.mem_nhds hy) subset_closure)]

theorem compact_zero_extension (hc : IsCompact Q) (hq : Q ⊆ D.carrier)
    {f : Point d → Point d} (hf : ∀ x ∈ D.carrier, ContDiffAt ℝ ∞ f x)
    (hz : ∀ x ∈ D.carrier, x ∉ Q → f x = 0) :
    ContDiff ℝ ∞ (D.carrier.indicator f) ∧ HasCompactSupport (D.carrier.indicator f) ∧
      tsupport (D.carrier.indicator f) ⊆ Q := by
  have hs : tsupport (D.carrier.indicator f) ⊆ Q := by
    apply closure_minimal _ hc.isClosed
    intro x hx
    by_contra hn
    by_cases h : x ∈ D.carrier
    · exact hx ((indicator_of_mem h _).trans (hz x h hn))
    exact hx (indicator_of_notMem h _)
  refine ⟨contDiff_iff_contDiffAt.mpr fun x => ?_,hc.of_isClosed_subset (isClosed_tsupport _) hs,hs⟩
  by_cases hx : x ∈ tsupport (D.carrier.indicator f)
  · apply (hf x (hq (hs hx))).congr_of_eventuallyEq
    filter_upwards [D.isOpen.mem_nhds (hq (hs hx))] with y hy
    exact indicator_of_mem hy _
  exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp hx)

theorem crossForce_compact (hc : IsCompact Q) (hq : Q ⊆ D.carrier)
    (ha : ContDiffOn ℝ ∞ A (closure D.carrier)) (hb : ContDiffOn ℝ ∞ B (closure D.carrier))
    (sa : D.GradientOutside Q A) (sb : D.GradientOutside Q B) :
    ContDiff ℝ ∞ (D.carrier.indicator (crossForce A B)) ∧
    HasCompactSupport (D.carrier.indicator (crossForce A B)) ∧
    tsupport (D.carrier.indicator (crossForce A B)) ⊆ Q :=
  compact_zero_extension hc hq (fun _ hx =>
    crossForce_smooth ((ha.mono subset_closure).contDiffAt (D.isOpen.mem_nhds hx))
      ((hb.mono subset_closure).contDiffAt (D.isOpen.mem_nhds hx)))
    (fun _ hx hq' => crossForce_zero (closure_diff_at ha hx) (closure_diff_at hb hx)
      (sa.symm hc.isClosed hx hq') (sb.symm hc.isClosed hx hq'))

theorem IsPotential.meanForce_compact (h : D.IsPotential Q A)
    (hc : IsCompact Q) (hq : Q ⊆ D.carrier) :
    ContDiff ℝ ∞ (D.carrier.indicator (meanForce A)) ∧
    HasCompactSupport (D.carrier.indicator (meanForce A)) ∧
    tsupport (D.carrier.indicator (meanForce A)) ⊆ Q := by
  apply compact_zero_extension hc hq
  · intro x hx
    have ha := (h.smooth.mono subset_closure).contDiffAt (D.isOpen.mem_nhds hx)
    exact (contDiffAt_const (c := (1/2 : ℝ))).smul (crossForce_smooth ha ha)
  intro x hx hxq
  have ha := closure_diff_at h.smooth hx
  have sa := h.gradientOutside.symm hc.isClosed hx hxq
  rw [meanForce,crossForce_zero ha ha sa sa,smul_zero]

end NavierStokes.Domain
