module

public import NavierStokes.Stress.WallDual
public import NavierStokes.Spaces.KernelError

/-!
# Preserving the harmonic and directional equations by inward regularisation

The shift is absorbed into the kernel. A single geometric neighbourhood
works for all annihilators and all members of the approximation sequence.
-/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
open scoped ContDiff RealInnerProductSpace Distributions Convolution

noncomputable section

namespace NavierStokes.Domain

open Potential

variable {d : ℕ} {D : Domain d}

namespace Kernel

variable (k : Kernel d) {x : Point d}

def inwardTest (h : ∀ z ∈ tsupport k.weight, x-z ∈ D.carrier) : 𝓓(D.region, ℝ) :=
  ⟨fun y => k.weight (x-y), k.smooth.comp (contDiff_const.sub contDiff_id),
    k.compact.comp_homeomorph (Homeomorph.subLeft x), by
      intro y hy
      have H : x-y ∈ tsupport k.weight :=
        tsupport_comp_subset_preimage (f := fun w => x-w) k.weight
          (continuous_const.sub continuous_id) hy
      simpa using h (x-y) H⟩

theorem reflected_dir (v : Point d) {f : Point d → ℝ} (hf : ContDiff ℝ ∞ f) :
    dir v (fun y => f (x-y)) = fun y => -dir v f (x-y) := by
  funext y
  rw [dir,fderiv_fun_comp _ (hf.differentiable (by simp) (x-y))
    (differentiableAt_id.const_sub x), ContinuousLinearMap.comp_apply,
    fderiv_const_sub, fderiv_fun_id, neg_apply, ContinuousLinearMap.id_apply,map_neg]
  rfl

theorem inwardTest_dir (h : ∀ z ∈ tsupport k.weight, x-z ∈ D.carrier) (v : Point d) :
    ⇑(partialTest v (k.inwardTest h)) = fun y => -dir v k.weight (x-y) := by
  rw [partialTest_coe]
  exact reflected_dir v k.smooth

theorem inwardTest_second (h : ∀ z ∈ tsupport k.weight, x-z ∈ D.carrier) (v : Point d) :
    ⇑(partialTest v (partialTest v (k.inwardTest h))) =
      fun y => dir v (dir v k.weight) (x-y) := by
  rw [partialTest_coe,k.inwardTest_dir]
  change dir v (fun y => (-dir v k.weight) (x-y)) = _
  rw [reflected_dir (f := -dir v k.weight) v (dir_smooth v k.smooth).neg]
  funext y
  rw [dir,fderiv_neg,neg_apply,neg_neg]
  rfl

theorem mollify_dir_test (u : D.Bulk ℝ)
    (h : ∀ z ∈ tsupport k.weight, x-z ∈ D.carrier) (v : Point d) :
    dir v (k.mollify (D.zeroExtend u)) x =
      -D.toDistribution u (partialTest v (k.inwardTest h)) := by
  rw [dir,k.mollify_fderiv,toDistribution_extended,← integral_neg,k.inwardTest_dir]
  simp [dir]

theorem mollify_second_test (u : D.Bulk ℝ)
    (h : ∀ z ∈ tsupport k.weight, x-z ∈ D.carrier) (v : Point d) :
    dir v (dir v (k.mollify (D.zeroExtend u))) x =
      D.toDistribution u (partialTest v (partialTest v (k.inwardTest h))) := by
  let F := dir v k.weight
  let w := D.zeroExtend u
  let L := (ContinuousLinearMap.lsmul ℝ ℝ (E := ℝ)).flip
  have he : dir v (k.mollify w) = (⇑w ⋆[L,volume] F) := by
    funext y
    rw [dir,k.mollify_fderiv]
    rfl
  have hf : ContDiff ℝ ∞ F := dir_smooth v k.smooth
  have hc : HasCompactSupport F :=
    k.compact.of_isClosed_subset (isClosed_tsupport _) (tsupport_fderiv_apply_subset ℝ v)
  have hu := (Lp.memLp w).locallyIntegrable (by simp)
  rw [he,dir,(hc.hasFDerivAt_convolution_right _ hu (hf.of_le (by simp)) x).fderiv,
    convolution_precompR_apply _ hu (hc.fderiv (𝕜 := ℝ)) (hf.continuous_fderiv (by simp)),
    toDistribution_extended,k.inwardTest_second]
  rfl

theorem mollify_harmonic {u : D.Bulk ℝ}
    (hΔ : ∀ φ, D.toDistribution u (testLaplacian φ) = 0)
    (h : ∀ z ∈ tsupport k.weight, x-z ∈ D.carrier) :
    Potential.lap (k.mollify (D.zeroExtend u)) x = 0 := by
  simp only [Potential.lap,k.mollify_second_test u h,← map_sum]
  exact hΔ (k.inwardTest h)

end Kernel

theorem Inward.harmonic_approx {U : Set (Point d)} (hi : D.Inward U)
    {u : D.Bulk ℝ} (hΔ : ∀ φ, D.toDistribution u (testLaplacian φ) = 0)
    {v : Point d} (hv : ∀ φ, D.toDistribution u (partialTest v φ) = 0) :
    ∃ f : ℕ → Point d → ℝ, (∀ n, ContDiff ℝ ∞ (f n)) ∧
      Tendsto (fun n => D.ambient (f n)) atTop (𝓝 u) ∧
      ∀ n x, x ∈ D.carrier ∩ U → Potential.lap (f n) x = 0 ∧ dir v (f n) x = 0 := by
  let r := fun n : ℕ => (1 : ℝ) / (n + 1)
  choose k hδ hk using fun n : ℕ => hi (r n) (by unfold r; positivity)
  refine ⟨fun n => (k n).mollify (D.zeroExtend u),fun n => (k n).mollify_smooth _,?_,?_⟩
  · refine (Kernel.approx_tendsto tendsto_one_div_add_atTop_nhds_zero_nat hδ u).congr
      fun n => Lp.ext ?_
    exact ((k n).approx_ae u).trans (D.ambient_ae ((k n).mollify_smooth _)).symm
  intro n x hx
  exact ⟨(k n).mollify_harmonic hΔ (hk n x hx),
    by rw [(k n).mollify_dir_test u (hk n x hx),hv,neg_zero]⟩

end NavierStokes.Domain
