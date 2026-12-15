module

public import NavierStokes.Linear.SmoothingWave
public import NavierStokes.Stress.LineMoments
public import NavierStokes.Pressure.LiftSkew
public import NavierStokes.Spaces.AreaFlux
import Mathlib.Tactic.Ring

/-! # Cancellation of the pressure-corrected force of a physical wave -/


@[expose] public section

open Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology NNReal
noncomputable section
namespace NavierStokes.Linear

open Domain Strong Stokes

open scoped ContDiff
namespace Smoothing

open Stress.Line
variable {n : ℕ} [NeZero n] {D : Domain n}
    {I : Set ℝ} {Q : Set (Point n)} {j : Fin n}

theorem no_pressure (v : D.VGraph) {φ : Point n → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    (∫ x, ⟪gradient φ x,D.massInclusion v x⟫ ∂D.bulk) = 0 := by
  have ht : D.HasTrace (D.massInclusion v) 0 :=
    H10.zero_trace ⟨v.val.snd,v.property.1.1,v.property.1.2⟩
  have h := ht.green_divFree hφ (D.divFree_of_mem_H v.property.2)
  apply (mul_eq_zero.mp (h.symm.trans (integral_eq_zero_of_ae ?_))).resolve_left
    (NNReal.coe_ne_zero.mpr (Area.surfaceScale_pos n).ne')
  filter_upwards [Lp.coeFn_zero (Point n) 2 D.surface] with x hx
  change (0 : D.Wall (Point n)) x = 0 at hx
  rw [hx,inner_zero_right,mul_zero]
  rfl

theorem wave_solenoidal (w : Wave D I Q j) (t : ℝ) {u : D.Velocity}
    (hu : ⇑u =ᵐ[D.bulk] w.A t) : D.DivFree u := by
  apply (Gauss.solenoidal_iff D u D.carrier).mpr
  intro φ hφ _ _
  have h := (w.spatial t).solenoidal.transport hφ.contDiffOn
  have hz : (∫ x, φ x * ⟪D.normal x,w.A t x⟫ ∂D.surface) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [D.ae_boundary] with x hx
    rw [w.tangent t x hx,mul_zero]
    rfl
  refine (integral_congr_ae ?_).trans ((mul_eq_zero.mp (h.symm.trans hz)).resolve_left
    (NNReal.coe_ne_zero.mpr (Area.surfaceScale_pos n).ne'))
  filter_upwards [hu] with x hx
  rw [hx,inner_gradient_left]

omit [NeZero n] in
theorem stress_smooth (hd : n=2 ∨ n=3) (v : D.VGraph) {f : Point n → Point n}
    (hf : ContDiff ℝ ∞ f) {u : D.Velocity} (hu : ⇑u =ᵐ[D.bulk] f) (hdv : D.DivFree u) :
    stress v u u = -(∫ x, ⟪fderiv ℝ f x (f x),D.massInclusion v x⟫ ∂D.bulk) := by
  have hm (i : Fin n) : MemLp (fun x => fderiv ℝ f x (axis i)) 2 D.bulk :=
    D.continuous_mem_bulk ((hf.continuous_fderiv (by simp)).clm_apply continuous_const)
  let z : D.Jet (Point n) := WithLp.toLp 2 (u,WithLp.toLp 2 fun i => (hm i).toLp _)
  have hz : D.Represents z f := ⟨hf,hu,fun i => (hm i).coeFn_toLp⟩
  let w : D.gradientGraph (Point n) := ⟨z,hz.hasGrad⟩
  let a := D.fourEmbed (Point n) hd w
  have ha : ⇑a =ᵐ[D.bulk] u := fourEmbed_ae hd w
  rw [← stressDual_eq v ha ha,stressDual_apply,D.mixedTrilinear_skew_full hd hdv ha v w]
  congr 1
  rw [D.mixedTrilinear_apply,← integral_finsetSum _ (fun i _ =>
    D.convection_integrable i a (w.val.snd i) (D.VEmbedFour hd v))]
  apply integral_congr_ae
  filter_upwards [ha.trans hu,D.VEmbedFour_ae hd v,ae_all_iff.mpr hz.2.2] with x hx hv hg
  change D.VEmbedFour hd v x = D.massInclusion v x at hv
  conv_rhs => rw [← sum_axis (f x),map_sum,sum_inner]
  apply Finset.sum_congr rfl
  intro i _
  change a x i * ⟪z.snd i x,D.VEmbedFour hd v x⟫ = _
  rw [hx,hv,hg i,map_smul,real_inner_smul_left]

omit [NeZero n] in
theorem bulk_pair_integrable {f : Point n → Point n} (hf : Continuous f) (v : D.Velocity) :
    Integrable (fun x => ⟪f x,v x⟫) D.bulk := by
  have hm := D.continuous_mem_bulk hf
  refine (L2.integrable_inner (𝕜 := ℝ) (hm.toLp _) v).congr ?_
  filter_upwards [hm.coeFn_toLp] with x hx
  rw [hx]

omit [NeZero n] in
theorem grad_cont {φ : Point n → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    Continuous (gradient φ) :=
  (InnerProductSpace.toDual ℝ (Point n)).symm.continuous.comp
    (hφ.continuous_fderiv (by simp))

theorem mean_pair (hd : n=2 ∨ n=3) (w : Wave D I Q j) (t : ℝ) {u : D.Velocity}
    (hu : ⇑u =ᵐ[D.bulk] w.A t) (v : D.VGraph) :
    (∫ x, ⟪Domain.meanForce (w.A t) x,D.massInclusion v x⟫ ∂D.bulk) =
      -(stress v u u / 2) := by
  have hs : ContDiff ℝ ∞ (w.A t) :=
    w.smooth.comp ((contDiff_const (c := t)).prodMk (contDiff_id (E := Point n)))
  have hp : ContDiff ℝ ∞ (fun x => ‖w.A t x‖ ^ 2) := by
    simpa only [real_inner_self_eq_norm_sq] using hs.inner ℝ hs
  have ha := bulk_pair_integrable (D := D) ((hs.continuous_fderiv (by simp)).clm_apply hs.continuous)
    (D.massInclusion v)
  have hb := bulk_pair_integrable (D := D) (grad_cont hp) (D.massInclusion v)
  simp only [Domain.meanForce_eq,inner_sub_left,real_inner_smul_left]
  rw [integral_sub (ha.const_mul (1/2)) (hb.const_mul (1/4)),integral_const_mul,
    integral_const_mul,no_pressure v hp,stress_smooth hd v hs hu (wave_solenoidal w t hu)]
  ring

open Stress
variable {ι : Type} [Fintype ι]

theorem corrected_pair (hd : n=2 ∨ n=3) (W : ι → Wave D I Q j)
    (f : Fin n → Smooth (SpaceTime n)) (p : Smooth (SpaceTime n)) (t : ℝ)
    {u : ι → D.Velocity} (hu : ∀ i, ⇑(u i) =ᵐ[D.bulk] (W i).A t)
    {z : D.Velocity} (hz : ⇑z =ᵐ[D.bulk] fun x =>
      assemble (corrected f W p) t x - assemble f t x) (v : D.VGraph) :
    ⟪z,D.massInclusion v⟫ = -(∑ i, stress v (u i) (u i)/2) := by
  have hi (i : ι) : Integrable (fun x =>
      ⟪Domain.meanForce ((W i).A t) x,D.massInclusion v x⟫) D.bulk := by
    have hs : ContDiff ℝ ∞ ((W i).A t) :=
      (W i).smooth.comp ((contDiff_const (c := t)).prodMk (contDiff_id (E := Point n)))
    have hp : ContDiff ℝ ∞ (fun x => ‖(W i).A t x‖ ^ 2) := by
      simpa only [real_inner_self_eq_norm_sq] using hs.inner ℝ hs
    apply bulk_pair_integrable (D := D)
    rw [show Domain.meanForce ((W i).A t) = (fun x => Domain.meanForce ((W i).A t) x) from rfl]
    simp only [Domain.meanForce_eq]
    exact ((continuous_const (y := (1/2:ℝ))).smul ((hs.continuous_fderiv (by simp)).clm_apply hs.continuous)).sub
      ((continuous_const (y := (1/4:ℝ))).smul (grad_cont hp))
  rw [L2.inner_def]
  have he : (fun x => ⟪z x,D.massInclusion v x⟫) =ᵐ[D.bulk] fun x =>
      (∑ i, ⟪Domain.meanForce ((W i).A t) x,D.massInclusion v x⟫) +
      ⟪gradient (atTime p t) x,D.massInclusion v x⟫ := by
    filter_upwards [hz,ae_restrict_mem D.isOpen.measurableSet] with x hx h
    rw [hx,corrected_eq f W p t h,add_assoc,add_sub_cancel_left,inner_add_left,sum_inner]
  rw [integral_congr_ae he,integral_add (integrable_finsetSum _ fun i _ => hi i)
    (bulk_pair_integrable (D := D) (grad_cont (atTime_smooth p t)) _),
    no_pressure v (atTime_smooth p t),add_zero,integral_finsetSum _ (fun i _ => hi i),
    ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => mean_pair hd (W i) t (hu i) v

end Smoothing
end NavierStokes.Linear
