module

public import NavierStokes.Spaces.Inward
public import NavierStokes.Spaces.ZeroExtend
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# One-sided regularisation of weak derivatives

At points where the reflected kernel is supported inside the open
domain it is an admissible test. No derivative of the zero extension
is taken across the wall.
-/

@[expose] public section

open Set Filter MeasureTheory
open scoped ContDiff Distributions Convolution

noncomputable section

namespace NavierStokes.Domain

variable {d : ℕ} {D : Domain d} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (k : Kernel d)

def Kernel.mollify (u : Ambient d E) : Point d → E :=
  (⇑u ⋆[(ContinuousLinearMap.lsmul ℝ ℝ (E := E)).flip, volume] k.weight)

theorem Kernel.mollify_apply (u : Ambient d E) (x : Point d) :
    k.mollify u x = ∫ z, k.weight z • u (x-z) := by
  rw [mollify,convolution_eq_swap]
  rfl

theorem Kernel.mollify_smooth (u : Ambient d E) :
    ContDiff ℝ ∞ (k.mollify u) :=
  k.compact.contDiff_convolution_right _ ((Lp.memLp u).locallyIntegrable (by simp)) k.smooth

theorem Kernel.mollify_fderiv (u : Ambient d E) (x v : Point d) :
    fderiv ℝ (k.mollify u) x v = ∫ y, fderiv ℝ k.weight (x-y) v • u y := by
  have hu := (Lp.memLp u).locallyIntegrable (by simp)
  rw [mollify, (k.compact.hasFDerivAt_convolution_right _ hu
    (k.smooth.of_le (by simp)) x).fderiv,
    convolution_precompR_apply _ hu (k.compact.fderiv (𝕜 := ℝ)) (k.smooth.continuous_fderiv (by simp))]
  rfl

theorem toDistribution_extended (u : D.Bulk E) (φ : 𝓓(D.region, ℝ)) :
    D.toDistribution u φ = ∫ y, φ y • D.zeroExtend u y := by
  change Distribution.ofFun D.region u volume ⊤ φ = _
  rw [Distribution.ofFun_apply (D.locallyIntegrable u)]
  apply integral_congr_ae
  filter_upwards [D.zeroExtend_ae u] with y hy
  rw [hy]
  by_cases h : y ∈ D.carrier
  · rw [indicator_of_mem h]
  · rw [(show φ y = 0 from φ.zero_on_compl h),zero_smul,zero_smul]

theorem Kernel.mollify_gradient {u : D.Bulk E} {g : D.Derivs E} (hg : D.HasGrad u g)
    {x : Point d} (hx : ∀ z ∈ tsupport k.weight, x-z ∈ D.carrier) (i : Fin d) :
    fderiv ℝ (k.mollify (D.zeroExtend u)) x (axis i) = k.mollify (D.zeroExtend (g i)) x := by
  let φ : 𝓓(D.region, ℝ) :=
    ⟨fun y => k.weight (x-y), k.smooth.comp (contDiff_const.sub contDiff_id),
      k.compact.comp_homeomorph (Homeomorph.subLeft x), by
        intro y hy
        have H : x-y ∈ tsupport k.weight :=
          tsupport_comp_subset_preimage (f := fun w => x-w) k.weight
            (continuous_const.sub continuous_id) hy
        simpa using hx (x-y) H⟩
  have he : k.mollify (D.zeroExtend (g i)) x = D.toDistribution (g i) φ := by
    rw [toDistribution_extended]
    rfl
  rw [k.mollify_fderiv, he, ← hg i, Distribution.lineDerivCLM_apply, toDistribution_extended,
    ← integral_neg]
  apply integral_congr_ae
  filter_upwards with y
  rw [TestFunction.lineDerivCLM_apply_of_le (by simp),
    (φ.contDiff.differentiable (by simp) y).lineDeriv_eq_fderiv]
  change _ = -(fderiv ℝ (fun w => k.weight (x-w)) y (axis i) • D.zeroExtend u y)
  rw [fderiv_fun_comp _ (k.smooth.differentiable (by simp) (x-y))
    (differentiableAt_id.const_sub x), ContinuousLinearMap.comp_apply,
    fderiv_const_sub, fderiv_fun_id, neg_apply, ContinuousLinearMap.id_apply,
    map_neg, neg_smul, neg_neg]

end NavierStokes.Domain
