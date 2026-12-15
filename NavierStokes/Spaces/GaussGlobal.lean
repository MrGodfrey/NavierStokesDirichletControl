module

public import NavierStokes.Spaces.GaussLocal
public import NavierStokes.Spaces.ExtensionNormal
public import NavierStokes.Spaces.ExtensionGrid
public import NavierStokes.Spaces.ZeroExtend
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# Smooth directional Gauss formula

Near each boundary point use an orthonormal frame whose directions are all
transverse and outgoing. Intersect the corresponding graph charts before
applying a smooth partition of unity on the closure.
-/

@[expose] public section

open Set Filter MeasureTheory
open scoped RealInnerProductSpace ContDiff Topology

noncomputable section

namespace NavierStokes.Domain.Gauss

variable {d : ℕ} [NeZero d] {D : Domain d} {f : Point d → ℝ}

theorem wall_int (D : Domain d) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (v : Point d) : Integrable (fun x => f x * ⟪D.normal x,v⟫) D.surface := by
  have hi : Integrable (fun x => f x * ⟪D.normalExtension x,v⟫) D.surface :=
    (hf.continuous.mul (D.normalExtension_smooth.continuous.inner continuous_const)
      ).integrable_of_hasCompactSupport hc.mul_right
  exact hi.congr (D.ae_boundary.mono fun x hx => by simp only [D.normalExtension_eq hx])

omit [NeZero d] in
theorem bulk_int (D : Domain d) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (v : Point d) : Integrable (fun x => fderiv ℝ f x v) D.bulk :=
  ((hf.continuous_fderiv (by simp)).clm_apply continuous_const).integrable_of_hasCompactSupport
    (hc.fderiv_apply ℝ v)

omit [NeZero d] in
theorem interior_direction (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (hs : tsupport f ⊆ D.carrier) (v : Point d) :
    (∫ x, f x * ⟪D.normal x,v⟫ ∂D.surface) =
      (Area.surfaceScale d : ℝ) * ∫ x, fderiv ℝ f x v ∂D.bulk := by
  have hw : (fun x => f x * ⟪D.normal x,v⟫) =ᵐ[D.surface] fun _ => 0 := by
    filter_upwards [D.ae_boundary] with x hx
    rw [D.isOpen.frontier_eq] at hx
    rw [image_eq_zero_of_notMem_tsupport (fun h => hx.2 (hs h)),zero_mul]
  have hd : Integrable (fun x => fderiv ℝ f x v) :=
    ((hf.continuous_fderiv (by simp)).clm_apply continuous_const).integrable_of_hasCompactSupport
      (hc.fderiv_apply ℝ v)
  have hi := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ := volume) (f := fun _ => (1 : ℝ)) (g := f) (v := v)
    (by simp) (by simpa using hd)
    (by simpa using hf.continuous.integrable_of_hasCompactSupport (μ := volume) hc)
    (fun _ _ => differentiableAt_const _) (fun x _ => hf.differentiable (by simp) x)
  simp at hi
  rw [integral_congr_ae hw,integral_zero,bulk,
    setIntegral_eq_integral_of_forall_compl_eq_zero,hi,mul_zero]
  intro x hx
  simp [fderiv_of_notMem_tsupport ℝ (show x ∉ tsupport f from fun h => hx (hs h))]

theorem local_direction {x : Point d} (hx : x ∈ closure D.carrier) :
    ∃ U : Set (Point d), IsOpen U ∧ x ∈ U ∧ ∀ f : Point d → ℝ,
      ContDiff ℝ ∞ f → HasCompactSupport f → tsupport f ⊆ U → ∀ v : Point d,
      (∫ y, f y * ⟪D.normal y,v⟫ ∂D.surface) =
        (Area.surfaceScale d : ℝ) * ∫ y, fderiv ℝ f y v ∂D.bulk := by
  by_cases h : x ∈ D.carrier
  · exact ⟨_,D.isOpen,h,fun _ => interior_direction⟩
  have hx' : x ∈ frontier D.carrier := by rw [D.isOpen.frontier_eq]; exact ⟨hx,h⟩
  obtain ⟨R,a,ha,hR⟩ := acute_frame (norm_ne_zero_iff.mp ((D.normal_unit hx').trans_ne one_ne_zero))
  let n := fun i => R (axis i)
  choose G hG using fun i => graph_exists hx' (show ‖n i‖ = 1 by unfold n; rw [
    R.norm_map,axis_norm]) (by unfold n; rw [hR]; exact ha)
  refine ⟨⋂ i, (G i).patch,isOpen_iInter_of_finite fun i => (G i).open_patch,
    mem_iInter.mpr hG,?_⟩
  intro f hf hc hs v
  let b := R.symm v
  have hv : v = ∑ i, b i • n i := by
    unfold n
    simp only [← map_smul, ← map_sum, sum_axis,b,R.apply_symm_apply]
  have hw (x) : f x * ⟪D.normal x,v⟫ = ∑ i, b i * (f x * ⟪D.normal x,n i⟫) := by
    rw [hv,inner_sum,Finset.mul_sum]
    simp only [real_inner_smul_right]
    exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _
  have hd (x) : fderiv ℝ f x v = ∑ i, b i * fderiv ℝ f x (n i) := by
    rw [hv,map_sum]
    simp [map_smul]
  simp_rw [hw,hd]
  rw [integral_finsetSum _ (fun i _ => (wall_int D hf hc (n i)).const_mul _),
    integral_finsetSum _ (fun i _ => (bulk_int D hf hc (n i)).const_mul _), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_const_mul, integral_const_mul,
    (G i).direction hf hc (hs.trans (iInter_subset (fun i => (G i).patch) i)),mul_left_comm]

/-- The normalization factor converts Euclidean area to the measure used for traces. -/
theorem integral_direction (D : Domain d) (hf : ContDiff ℝ ∞ f) (v : Point d) :
    (∫ x, f x * ⟪D.normal x,v⟫ ∂D.surface) =
      (Area.surfaceScale d : ℝ) * ∫ x, fderiv ℝ f x v ∂D.bulk := by
  choose U ho hx hU using fun x : closure D.carrier => local_direction (D := D) x.property
  have hcov : closure D.carrier ⊆ ⋃ i, U i :=
    fun x h => mem_iUnion.mpr ⟨⟨x,h⟩,hx _⟩
  obtain ⟨s,χ,V,hV,hKV,hχ,hs⟩ := finite_smooth_partition U ho D.compact_closure hcov
  let g := fun i => χ i * f
  have hg i : ContDiff ℝ ∞ (g i) := (hχ i).1.mul hf
  have hc i : HasCompactSupport (g i) := (hχ i).2.1.mul_right
  have ht i : tsupport (g i) ⊆ U i := tsupport_mul_subset_left.trans (hχ i).2.2.1
  have he (x) (hx : x ∈ V) : ∑ i ∈ s, g i x = f x := by
    simp only [g,Pi.mul_apply,← Finset.sum_mul,hs x hx,one_mul]
  have hd (x) (hx : x ∈ V) : ∑ i ∈ s, fderiv ℝ (g i) x v = fderiv ℝ f x v := by
    have hh : (fun y => ∑ i ∈ s, g i y) =ᶠ[𝓝 x] f :=
      eventually_of_mem (hV.mem_nhds hx) fun y hy => he y hy
    have H := hh.fderiv_eq (𝕜 := ℝ)
    rw [fderiv_fun_sum (fun i _ => (hg i).differentiable (by simp) x)] at H
    rw [← sum_apply,H]
  calc
    _ = ∫ x, ∑ i ∈ s, g i x * ⟪D.normal x,v⟫ ∂D.surface := by
      apply integral_congr_ae
      filter_upwards [D.ae_boundary] with x hx
      rw [← Finset.sum_mul, he _ (hKV (frontier_subset_closure hx))]
    _ = (Area.surfaceScale d : ℝ) * ∫ x, ∑ i ∈ s, fderiv ℝ (g i) x v ∂D.bulk := by
      rw [integral_finsetSum _ (fun i _ => wall_int D (hg i) (hc i) v),
        integral_finsetSum _ (fun i _ => bulk_int D (hg i) (hc i) v), Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => hU i (g i) (hg i) (hc i) (ht i) v
    _ = _ := by
      congr 1
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem D.isOpen.measurableSet] with x hx using
        hd x (hKV (subset_closure hx))

end NavierStokes.Domain.Gauss
