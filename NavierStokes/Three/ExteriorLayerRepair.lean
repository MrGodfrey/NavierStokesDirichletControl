module

public import NavierStokes.Three.Signal
public import NavierStokes.Stress.RotationPhase
public import NavierStokes.Three.WallCombine

/-! # A harmonic repair depends linearly on its wall flux -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace Distributions

namespace NavierStokes.Three

open Domain Stress Stress.External.Rigid Layers

variable {D : Domain 3} {Q : Set (Point 3)} {T : D.TubeWidth}
  {ι J : Type} {B C κ δ : ℝ}

namespace Exterior

variable (M : Exterior D Q ι) (T : D.TubeWidth)

theorem harmonic_vanish {F : Point 3 → Point 3} {p : Point 3 → ℝ}
    (hF : D.SmoothSolenoidal F)
    (hp : ContDiffOn ℝ ∞ p (closure D.carrier))
    (hg : EqOn (gradient p) F D.carrier)
    (hn : ∀ x ∈ frontier D.carrier, ⟪D.normal x,F x⟫ = 0) :
    EqOn F 0 D.carrier := by
  have he := hF.transport hp
  have hz : (∫ x, p x * ⟪D.normal x,F x⟫ ∂D.surface) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [D.ae_boundary] with x hx
    rw [hn _ hx,mul_zero,Pi.zero_apply]
  rw [hz] at he
  have hi := (mul_eq_zero.mp he.symm).resolve_left (NNReal.coe_ne_zero.mpr
    (Area.surfaceScale_pos 3).ne')
  have h : (∫ x, ‖F x‖ ^ 2 ∂D.bulk) = 0 := by
    refine Eq.trans (integral_congr_ae ?_) hi
    filter_upwards [ae_restrict_mem D.isOpen.measurableSet] with x hx
    rw [← inner_gradient_left,hg hx,real_inner_self_eq_norm_sq]
  have hc : ContinuousOn (fun x => ‖F x‖ ^ 2) (closure D.carrier) :=
    hF.smooth.continuousOn.norm.pow 2
  have ha : (fun x => ‖F x‖ ^ 2) =ᵐ[D.bulk] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _)
      ((hc.integrableOn_compact D.compact_closure).mono_set subset_closure)).mp h
  intro x hx
  have ht := Measure.eqOn_of_ae_eq (μ := volume) ha (hc.mono subset_closure)
    continuousOn_const (by rw [D.isOpen.interior_eq]; exact subset_closure) hx
  simpa using ht

theorem repair_mix {f g q : Point 3 → ℝ} {a b : ℝ}
    (hf : WallLoad D f) (hg : WallLoad D g) (hq : WallLoad D q)
    (he : ∀ x ∈ frontier D.carrier, q x = a*f x + b*g x) {x : Point 3} (hx : x ∈ D.carrier) :
    T.repair q x = a • T.repair f x + b • T.repair g x := by
  let V := T.repair q - (a • T.repair f + b • T.repair g)
  let p := T.harmonic q - (a • T.harmonic f + b • T.harmonic g)
  have hs {u : Point 3 → ℝ} (hu : WallLoad D u) := T.harmonic_smooth hu.smooth.contDiffOn
  have hd {u : Point 3 → ℝ} (hu : WallLoad D u) := T.repair_solenoidal hu.smooth.contDiffOn hu.flux
  have hv : D.SmoothSolenoidal V := (hd hq).sub (((hd hf).smul a).add ((hd hg).smul b))
  have hp : ContDiffOn ℝ ∞ p (closure D.carrier) :=
    (hs hq).sub (((hs hf).const_smul a).add ((hs hg).const_smul b))
  have hm : EqOn (gradient p) V D.carrier := by
    intro y hy
    have hr {u : Point 3 → ℝ} (hu : WallLoad D u) : gradient (T.harmonic u) y = T.repair u y := by
      rw [← T.harmonic_gradient hu.smooth.contDiffOn (subset_closure hy),gradientWithin,
        fderivWithin_of_mem_nhds (mem_of_superset (D.isOpen.mem_nhds hy) subset_closure)]
      rfl
    have h₁ := closure_diff_at (hs hf) hy
    have h₂ := closure_diff_at (hs hg) hy
    have h₃ := closure_diff_at (hs hq) hy
    apply ext_inner_right ℝ
    intro w
    simp only [p,V,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,inner_sub_left,inner_add_left,
      real_inner_smul_left,← hr hf,← hr hg,← hr hq,inner_gradient_left]
    rw [fderiv_sub h₃ ((h₁.const_smul a).add (h₂.const_smul b)),
      fderiv_add (h₁.const_smul a) (h₂.const_smul b),
      fderiv_const_smul h₁ a,fderiv_const_smul h₂ b]
    rfl
  have hw (y) (hy : y ∈ frontier D.carrier) : ⟪D.normal y,V y⟫ = 0 := by
    simp only [V,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,inner_sub_right,inner_add_right,
      real_inner_smul_right,T.repair_normal hf.smooth.contDiffOn hy,
      T.repair_normal hg.smooth.contDiffOn hy,T.repair_normal hq.smooth.contDiffOn hy,he y hy,sub_self]
  exact sub_eq_zero.mp (harmonic_vanish hv hp hm hw hx)

theorem wall_load (i : ι × Bool) : WallLoad D (D.surfaceDiv (M.A i)) :=
  ⟨D.surfaceDiv_smooth (M.smooth i),integral_surfaceDiv (M.smooth i) (fun _ hx => M.tangent i hx)⟩

theorem wall_div (i : ι × Bool) {x : Point 3} (hx : x ∈ frontier D.carrier) :
    D.surfaceDiv (M.A i) x = D.surfaceDiv (gradient (M.φ i)) x := by
  have hz : x ∉ tsupport (M.H i) := fun h =>
    (D.isOpen.frontier_eq ▸ hx : x ∈ closure D.carrier \ D.carrier).2 ((M.H i).tsupport_subset h)
  have he : M.A i =ᶠ[𝓝 x] gradient (M.φ i) := by
    filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hz] with y hy
    rw [A,image_eq_zero_of_notMem_tsupport hy,zero_smul,add_zero]
  simp only [surfaceDiv,he.fderiv_eq]

end Exterior

end NavierStokes.Three
