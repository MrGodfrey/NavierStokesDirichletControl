module

public import NavierStokes.Layers.CollarNeumann

/-! # The harmonic correction and tangency of the corrected layer (§4.1) -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

namespace NavierStokes.Domain.TubeWidth

variable {d : ℕ} [NeZero d] {D : Domain d} (T : D.TubeWidth)
  {q : Point d → ℝ} {x : Point d} {δ : ℝ}

theorem harmonic_laplace (hq : ContDiffOn ℝ ∞ q (closure D.carrier))
    (hz : (∫ x, q x ∂D.surface) = 0) (hx : x ∈ closure D.carrier) :
    D.laplaceWithin (T.harmonic q) x = 0 := by
  have hs := T.repair_solenoidal hq hz
  have he : EqOn (D.divWithin (T.repair q)) 0 D.carrier := by
    intro z h
    rw [D.divWithin_eq _ h,hs.div _ h,Pi.zero_apply]
  have he' := he.of_subset_closure (D.divWithin_smooth hs.smooth).continuousOn
    continuousOn_const subset_closure (Subset.refl _)
  refine Eq.trans ?_ (he' hx)
  apply Finset.sum_congr rfl
  intro i _
  have hi : EqOn (fun z => fderivWithin ℝ (T.harmonic q) (closure D.carrier) z (axis i))
      (fun z => T.repair q z i) (closure D.carrier) := by
    intro z h
    dsimp only
    rw [← inner_gradientWithin_left,T.harmonic_gradient hq h,axis,EuclideanSpace.inner_single_right]
    simp
  rw [fderivWithin_congr' hi hx]

theorem repair_family {q : ℝ → Point d → ℝ} (h : D.ScalarFamily q) :
    ContDiffOn ℝ ∞ (Function.uncurry (fun t => T.repair (q t))) (univ ×ˢ closure D.carrier) := by
  have hs : ContDiff ℝ ∞ (Function.uncurry (fun t => T.seed (q t))) :=
    T.seedWeight.pull_family h
  have hc : ContDiff ℝ ∞ (Function.uncurry (fun w : ℝ × Point d => T.seed (q w.1))) :=
    hs.comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)
  apply D.lerayVelocity_joint
  exact ((InnerProductSpace.toDual ℝ (Point d)).symm.contDiff.comp
    (hc.fderiv contDiff_snd (by simp))).contDiffOn

variable (P : D.TailProfile)

def corrected (δ : ℝ) := T.solenoidal P δ + δ • T.repair (P.Q 0)

omit [NeZero d] in
theorem Q_wall_smooth (z : ℝ) : ContDiffOn ℝ ∞ (P.Q z) (closure D.carrier) :=
  (D.surfaceDiv_smooth (P.tail_smooth z)).contDiffOn

theorem corrected_tangent (δ : ℝ) (hx : x ∈ frontier D.carrier) :
    ⟪D.normal x,T.corrected P δ x⟫ = 0 := by
  have he := T.solenoidal_normal P δ hx
  rw [T.inward_wall hx,inner_neg_left,neg_eq_iff_eq_neg] at he
  rw [corrected,Pi.add_apply,Pi.smul_apply,inner_add_right,real_inner_smul_right,
    T.repair_normal (Q_wall_smooth P 0) hx,he,neg_add_cancel]

theorem corrected_solenoidal (hδ : 0 < δ) : D.SmoothSolenoidal (T.corrected P δ) := by
  have hu := T.solenoidal_smooth P hδ
  have hv := T.repair_solenoidal (Q_wall_smooth P 0) P.integral_Q_zero
  refine ⟨hu.contDiffOn.add (contDiffOn_const.smul hv.smooth),?_⟩
  intro x hx
  have h₁ (i : Fin d) := (contDiff_euclidean.mp hu i).differentiable (by simp) x
  have h₂ (i : Fin d) := closure_diff_at (contDiffOn_euclidean.mp hv.smooth i) hx
  have hd := T.solenoidal_div P hδ hx
  rw [Piola.div_coords (hu.differentiable (by simp) x)] at hd
  change ∑ i, fderiv ℝ ((fun y => T.solenoidal P δ y i) +
    δ • (fun y => T.repair (P.Q 0) y i)) x (axis i) = 0
  simp_rw [fun i => fderiv_add (h₁ i) ((h₂ i).const_smul δ),
    fun i => fderiv_const_smul (h₂ i) δ,add_apply,smul_apply,smul_eq_mul]
  rw [Finset.sum_add_distrib,hd,← Finset.mul_sum,hv.div _ hx,mul_zero,add_zero]

theorem harmonic_spec (hδ : 0 < δ) :
    let p := T.harmonic (P.Q 0)
    let B := T.repair (P.Q 0)
    ContDiffOn ℝ ∞ p (closure D.carrier) ∧
    (∫ x, p x ∂D.bulk) = 0 ∧
    (∀ x ∈ closure D.carrier, D.laplaceWithin p x = 0 ∧
      gradientWithin p (closure D.carrier) x = B x) ∧
    D.SmoothSolenoidal B ∧ D.SmoothSolenoidal (T.solenoidal P δ + δ • B) ∧
    ∀ x ∈ frontier D.carrier, ⟪T.inward x,B x⟫ = -P.Q 0 x ∧
      ⟪D.normal x,(T.solenoidal P δ + δ • B) x⟫ = 0 := by
  have h := Q_wall_smooth P 0
  have hz := P.integral_Q_zero
  refine ⟨T.harmonic_smooth h,T.harmonic_mean h,
    fun _ hx => ⟨T.harmonic_laplace h hz hx,T.harmonic_gradient h hx⟩,
    T.repair_solenoidal h hz,T.corrected_solenoidal P hδ,fun x hx => ⟨?_,T.corrected_tangent P δ hx⟩⟩
  rw [T.inward_wall hx,inner_neg_left,T.repair_normal h hx]

end NavierStokes.Domain.TubeWidth
