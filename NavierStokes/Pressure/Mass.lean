module

public import NavierStokes.Pressure.TestInverse
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Spatial slice integrals of spacetime tests

The integral of any spatial derivative vanishes. We compute the
derivative of a translation-invariant integral at the origin, restricting
the parameter to one compact set valid for all sufficiently small shifts.
-/

@[expose] public section

namespace NavierStokes.Pressure

noncomputable section

open Filter Set MeasureTheory Metric TopologicalSpace
open scoped ContDiff Distributions Topology

variable {d : ℕ} {V : Opens (SpaceTime d)}

theorem exists_density (c : Point d) {r : ℝ} (hr : 0 < r) :
    ∃ ρ : 𝓓(openBall c r, ℝ), (∫ y, ρ y) = 1 := by
  obtain ⟨f, hs, hc, hd, hpos, hx⟩ :=
    exists_contDiff_tsupport_subset (n := ⊤) (ball_mem_nhds c hr)
  let α := ∫ y, f y
  have ha : 0 < α := hd.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero hc
    (fun x => (hpos (mem_range_self x)).1) (hx.trans_ne one_ne_zero)
  let ρ : 𝓓(openBall c r, ℝ) := ⟨f, hd, hc, hs⟩
  refine ⟨α⁻¹ • ρ, ?_⟩
  change (∫ y, α⁻¹ * f y) = 1
  rw [integral_const_mul]
  exact inv_mul_cancel₀ ha.ne'

theorem sliceMass_eq {f : SpaceTime d → ℝ} {K : Set (SpaceTime d)}
    (h : EqOn f 0 Kᶜ) (t : ℝ) :
    sliceMass f t = ∫ y in Prod.snd '' K, f (t,y) :=
  (setIntegral_eq_integral_of_forall_compl_eq_zero (s := Prod.snd '' K) (f := fun y => f (t,y))
    (fun y hy => h (fun hz => hy ⟨(t,y), hz, rfl⟩))).symm

theorem slice_integrable {f : SpaceTime d → ℝ} (hc : HasCompactSupport f)
    (hf : Continuous f) (t : ℝ) : Integrable (fun y => f (t,y)) :=
  (hf.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
    (HasCompactSupport.intro (hc.image continuous_snd)
      fun y hy => image_eq_zero_of_notMem_tsupport (f := f) (fun hz => hy ⟨(t,y), hz, rfl⟩))

theorem sliceMass_add {f g : SpaceTime d → ℝ}
    (hfc : HasCompactSupport f) (hf : Continuous f)
    (hgc : HasCompactSupport g) (hg : Continuous g) (t : ℝ) :
    sliceMass (f+g) t = sliceMass f t + sliceMass g t :=
  integral_add (slice_integrable hfc hf t) (slice_integrable hgc hg t)

theorem sliceMass_smul (b : ℝ) (f : SpaceTime d → ℝ) (t : ℝ) :
    sliceMass (b • f) t = b • sliceMass f t := integral_smul b (fun y => f (t,y))

theorem sliceMass_dx (i : Fin d) (f : 𝓓(V, ℝ)) (t : ℝ) : sliceMass (dx i f) t = 0 := by
  let K := (fun p : SpaceTime d × Point d => p.1.2 - p.2) ''
    (tsupport f ×ˢ closedBall (0 : Point d) 1)
  have hK : IsCompact K :=
    (f.hasCompactSupport.prod (isCompact_closedBall _ _)).image
      ((continuous_snd.comp continuous_fst).sub continuous_snd)
  let F := fun (x y : Point d) => f (t,x+y)
  have hs : ContDiff ℝ ∞ F.uncurry :=
    f.contDiff.comp (contDiff_const.prodMk (contDiff_fst.add contDiff_snd))
  have he : (fun x => ∫ y in K, F x y) =ᶠ[𝓝 (0 : Point d)] fun _ => sliceMass f t := by
    filter_upwards [closedBall_mem_nhds (0 : Point d) zero_lt_one] with x hx
    have hz (y : Point d) (hy : y ∉ K) : F x y = 0 := by
      apply image_eq_zero_of_notMem_tsupport (f := ⇑f) (x := (t,x+y))
      intro h
      exact hy ⟨((t,x+y),x), ⟨h, hx⟩, add_sub_cancel_left x y⟩
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero hz]
    exact integral_add_left_eq_self (fun y => f (t,y)) x
  have hd : (∫ y in K, fderiv ℝ (fun x => F x y) 0 (axis i)) = 0 := by
    rw [← param_deriv_apply hK hs, he.fderiv_eq]
    simp
  have hp (y : Point d) : fderiv ℝ (fun x => F x y) 0 (axis i) = dx i f (t,y) := by
    let L := ContinuousLinearMap.inr ℝ ℝ (Point d)
    have h : HasFDerivAt (fun x : Point d => (t,x+y)) L 0 := by
      exact (hasFDerivAt_const t (0 : Point d)).prodMk ((hasFDerivAt_id _).add_const y)
    have h' := ((f.contDiff.differentiable (by simp)) _).hasFDerivAt.comp (0 : Point d) h
    rw [dx_apply, show (fun x => F x y) = (f ∘ fun x => (t,x+y)) from rfl, h'.fderiv, zero_add]
    rfl
  have hz (y : Point d) (hy : y ∉ K) : dx i f (t,y) = 0 := by
    rw [dx_apply]
    apply image_eq_zero_of_notMem_tsupport (f := fun z => fderiv ℝ f z (0,axis i))
    intro h
    exact hy ⟨((t,y),0), ⟨tsupport_fderiv_apply_subset ℝ _ h, mem_closedBall_self zero_le_one⟩,
      sub_zero _⟩
  simp only [hp] at hd
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hz] at hd
  exact hd

end
end NavierStokes.Pressure
