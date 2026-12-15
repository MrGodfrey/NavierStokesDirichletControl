module

public import NavierStokes.Stress.SignPatch
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A trace in the planar constraint hyperplane with strictly signed moment

Subtract a multiple of the same plateau from the horizontal coordinate
times the plateau. This preserves the prescribed nonzero derivative at
its centre while imposing the zero normal moment exactly.
-/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ContDiff RealInnerProductSpace Distributions BoundedContinuousFunction

noncomputable section

namespace NavierStokes.Domain

variable {d : ℕ} (D : Domain d)

theorem jetGradient_smooth (g : Point d → ℝ) (hg : ContDiff ℝ ∞ g)
    (x : frontier D.carrier) (i : Fin d) :
    D.jetGradient (D.wallJets 1 g) x i = fderiv ℝ g x.val (D.wallAxis i x.val) := by
  rw [D.jetGradient_apply,wallJets_apply hg.contDiffOn]
  change fderivWithin ℝ g _ _ _ = _
  rw [fderivWithin_eq_fderiv (D.uniqueDiffOn_closure x.val (frontier_subset_closure x.property))
    (hg.differentiable (by simp) x.val)]

variable (P : Domain 2)

theorem wallAxis_horizontal {x : Point 2} (hx : x ∈ frontier P.carrier)
    (hn : P.normal x 1 ≠ 0) : P.wallAxis 0 x 0 ≠ 0 := by
  have he := congrArg (fun r : ℝ => r ^ 2) (P.normal_unit hx)
  simp only [PiLp.norm_sq_eq_of_L2,Fin.sum_univ_two,Real.norm_eq_abs,sq_abs,one_pow] at he
  simp only [wallAxis,P.normalExtension_eq hx,PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul]
  rw [show (axis 0 : Point 2) 0 = 1 by simp [axis]]
  nlinarith [sq_pos_of_ne_zero hn]

theorem planar_sign_trace {a : ℝ} (ha : a ≠ 0) :
    ∃ g : Point 2 → ℝ, ContDiff ℝ ∞ g ∧
      (∫ x, g x * ⟪P.normal x,axis 1⟫ ∂P.surface) = 0 ∧
      0 < P.jetMoment (a • axis 1) (P.wallJets 1 g) := by
  let v := a • (axis 1 : Point 2)
  have hv : v ≠ 0 := smul_ne_zero ha (by simp [axis])
  obtain ⟨x,hx,h⟩ := P.normal_positive hv
  obtain ⟨χ,hχ,he,hs,hp⟩ := P.normal_bump hx h
  have hn : P.normal x 1 ≠ 0 := by
    intro hz
    simp [v,real_inner_smul_right,axis,EuclideanSpace.inner_single_right,hz] at h
  let f := fun y : Point 2 => χ y * y 0
  have hf : ContDiff ℝ ∞ f := hχ.mul (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).contDiff
  let L := P.normalConstraint 1 v
  let b := -L (P.wallJets 1 f) / L (P.wallJets 1 χ)
  let g := f + b • χ
  have hg : ContDiff ℝ ∞ g := hf.add (hχ.const_smul b)
  have hz : L (P.wallJets 1 g) = 0 := by
    rw [show g = f + b • χ from rfl,wallJets_add (g := b • χ) hf.contDiffOn (hχ.const_smul b).contDiffOn,
      wallJets_smul hχ.contDiffOn,map_add,map_smul,smul_eq_mul]
    exact (congrArg (L (P.wallJets 1 f) + ·) (div_mul_cancel₀ _ hp.ne')).trans
      (add_neg_cancel _)
  refine ⟨g,hg,?_,P.positive_jetMoment ?_ (x := ⟨x,hx⟩) ?_⟩
  · rw [show L = P.normalConstraint 1 v from rfl,P.normalConstraint_apply _ _ hg.contDiffOn] at hz
    simp only [v,real_inner_smul_right,← mul_assoc,mul_comm _ a] at hz
    simp_rw [mul_assoc a,integral_const_mul] at hz
    exact (mul_eq_zero.mp hz).resolve_left ha
  · intro y hy
    apply hs y y.property
    by_contra hn'
    have he' : g =ᶠ[𝓝 y.val] 0 := by
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hn'] with z hz'
      simp [g,f,hz']
    apply hy
    apply PiLp.ext
    intro i
    rw [P.jetGradient_smooth g hg y i,he'.fderiv_eq]
    simp
  · intro hy
    have hel : g =ᶠ[𝓝 x] (fun z => z 0 + b) := by
      filter_upwards [he] with z hz'
      simp [g,f,hz']
    have h0 := P.jetGradient_smooth g hg ⟨x,hx⟩ 0
    rw [hy] at h0
    change (0 : ℝ) = fderiv ℝ g x (P.wallAxis 0 x) at h0
    rw [hel.fderiv_eq] at h0
    let π₀ := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0
    change (0 : ℝ) = fderiv ℝ (fun z => π₀ z + b) x (P.wallAxis 0 x) at h0
    rw [(π₀.hasFDerivAt.add_const b).fderiv] at h0
    exact P.wallAxis_horizontal hx hn h0.symm

end NavierStokes.Domain
