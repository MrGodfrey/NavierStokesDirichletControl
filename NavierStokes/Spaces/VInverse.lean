module

public import NavierStokes.Spaces.VParts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Coefficients for spatial derivatives of the pushed fields

If B is the differential of the inward deformation, the derivative in direction j
is transferred to the ℓ-th input derivative with matrix coefficient (B⁻¹)ℓj B.
-/

@[expose] public section

open Set MeasureTheory Filter Metric
open scoped ContDiff RealInnerProductSpace Pointwise Topology

noncomputable section

namespace NavierStokes.Domain

variable {d : ℕ} {D : Domain d}

namespace InwardFlow

variable (F : D.InwardFlow)

/-- Global invertibility is only required for the differential, never for the map. -/
def regular (δ : ℝ) : Prop := ∀ x, (fderiv ℝ (F.phi δ) x).IsInvertible

theorem regular_zero : F.regular 0 := by
  intro x
  rw [show F.phi 0 = id from funext F.phi_zero,fderiv_id]
  exact ⟨ContinuousLinearEquiv.refl ℝ _, rfl⟩

theorem eventually_regular : ∀ᶠ δ in 𝓝[>] (0 : ℝ), F.regular δ := by
  have hid : (ContinuousLinearMap.id ℝ (Point d)).IsInvertible :=
    ⟨ContinuousLinearEquiv.refl ℝ _, rfl⟩
  obtain ⟨r,hr,h⟩ := Metric.eventually_nhds_iff.mp hid.eventually_nhds
  obtain ⟨C,hC,hb⟩ := F.deriv_bound
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (div_pos hr hC))] with δ hd hδ
  intro x
  apply h
  rw [dist_eq_norm]
  apply (hb δ x).trans_lt
  rw [abs_of_pos (show 0 < δ from hd)]
  exact (lt_div_iff₀ hC).mp hδ

def coeff (j i : Fin d) (δ : ℝ) (x : Point d) : SpatialEnd d :=
  ((fderiv ℝ (F.phi δ) x).inverse (axis j)) i • fderiv ℝ (F.phi δ) x

def coeffDeriv (j i : Fin d) (δ : ℝ) (x : Point d) : SpatialEnd d :=
  fderiv ℝ (F.coeff j i δ) x (axis i)

theorem coeff_zero (j i : Fin d) (x : Point d) :
    F.coeff j i 0 x = (axis j) i • ContinuousLinearMap.id ℝ _ := by
  rw [coeff,show F.phi 0 = id from funext F.phi_zero,fderiv_id,ContinuousLinearMap.inverse_id]
  rfl

theorem coeffDeriv_zero (j i : Fin d) (x : Point d) : F.coeffDeriv j i 0 x = 0 := by
  rw [coeffDeriv,show F.coeff j i 0 = fun x => _ from funext (F.coeff_zero j i)]
  simp

theorem jacobian_smooth :
    ContDiff ℝ ∞ (fun p : ℝ × Point d => fderiv ℝ (F.phi p.1) p.2) := by
  simp only [F.phi_fderiv]
  exact contDiff_const.add (contDiff_fst.smul
    ((F.smooth.fderiv_right (by simp)).comp contDiff_snd))

theorem coeff_at (j i : Fin d) {δ : ℝ} (hr : F.regular δ) (x : Point d) :
    ContDiffAt ℝ ∞ (Function.uncurry (F.coeff j i)) (δ,x) := by
  let J := fun p : ℝ × Point d => fderiv ℝ (F.phi p.1) p.2
  have hc : ContDiffAt ℝ ∞ J (δ,x) := F.jacobian_smooth.contDiffAt
  have hi : ContDiffAt ℝ ∞ (fun p => (J p).inverse) (δ,x) :=
    (hr x).contDiffAt_map_inverse.comp (f := J) (δ,x) hc
  exact (((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt).comp _
    (hi.clm_apply (contDiffAt_const (c := axis j)))).smul hc

theorem coeff_smooth (j i : Fin d) {δ : ℝ} (hr : F.regular δ) :
    ContDiff ℝ ∞ (F.coeff j i δ) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  exact (F.coeff_at j i hr x).comp x
    (contDiffAt_const.prodMk contDiffAt_id)

theorem coeffDeriv_at (j i : Fin d) {δ : ℝ} (hr : F.regular δ) (x : Point d) :
    ContDiffAt ℝ ∞ (Function.uncurry (F.coeffDeriv j i)) (δ,x) := by
  let f := fun (p : ℝ × Point d) (z : Point d) => F.coeff j i p.1 z
  have hf : ContDiffAt ℝ ∞ f.uncurry ((δ,x),x) :=
    (F.coeff_at j i hr x).comp (f := fun z : (ℝ × Point d) × Point d => (z.1.1,z.2))
      ((δ,x),x) ((contDiffAt_fst.comp _ contDiffAt_fst).prodMk contDiffAt_snd)
  have ht : ContDiffAt ℝ ∞ (fun p : ℝ × Point d => fderiv ℝ (f p) p.2) (δ,x) :=
    hf.fderiv contDiffAt_snd (by simp)
  exact ht.clm_apply contDiffAt_const

theorem coeffDeriv_continuous (j i : Fin d) {δ : ℝ} (hr : F.regular δ) :
    Continuous (F.coeffDeriv j i δ) :=
  ((F.coeff_smooth j i hr).continuous_fderiv (by simp)).clm_apply continuous_const

/-- Contraction of the x derivatives of the kernel gives minus its y derivative. -/
theorem coeff_contract (j : Fin d) {δ : ℝ} (hr : F.regular δ)
    {ρ : Point d → ℝ} (hρ : ContDiff ℝ ∞ ρ) (x y v : Point d) :
    (∑ i, fderiv ℝ (fun z => ρ (y - F.phi δ z)) x (axis i) • F.coeff j i δ x v) =
      -(fderiv ℝ (fun z => ρ (z - F.phi δ x)) y (axis j) • fderiv ℝ (F.phi δ) x v) := by
  let B := fderiv ℝ (F.phi δ) x
  let w := B.inverse (axis j)
  let k := fun z => ρ (y - F.phi δ z)
  have he : B w = axis j := by
    change (B ∘L B.inverse) (axis j) = _
    rw [(show B.IsInvertible from hr x).self_comp_inverse]
    rfl
  have hsum : (∑ i, fderiv ℝ k x (axis i) • F.coeff j i δ x v) =
      fderiv ℝ k x w • B v := by
    conv_rhs => rw [← sum_axis w,map_sum,Finset.sum_smul]
    apply Finset.sum_congr rfl
    intro i _
    change _ • (w i • B v) = _
    rw [map_smul,smul_eq_mul,smul_smul,mul_comm]
  have dρ := (hρ.differentiable (by simp) (y - F.phi δ x)).hasFDerivAt
  have dx := dρ.comp x ((((F.phi_smooth δ).differentiable (by simp) x).hasFDerivAt).const_sub y)
  have dy := dρ.comp y ((hasFDerivAt_id (𝕜 := ℝ) y).sub_const (F.phi δ x))
  simp only [Function.comp_def,id] at dx dy
  refine hsum.trans ?_
  unfold k
  rw [dx.fderiv,dy.fderiv]
  simp only [ContinuousLinearMap.comp_apply,neg_apply,ContinuousLinearMap.id_apply,map_neg,neg_smul]
  rw [show fderiv ℝ (F.phi δ) x w = axis j from he]

end InwardFlow

end NavierStokes.Domain
