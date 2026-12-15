module

public import NavierStokes.Potential.RungeGreen
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-! # Pointwise homogeneous Neumann condition on the wall -/

@[expose] public section

open Set Filter MeasureTheory Topology
open scoped Distributions ContDiff RealInnerProductSpace

noncomputable section

namespace NavierStokes.Domain

variable {d : ℕ} [NeZero d] {D : Domain d}

theorem wall_zero_of_integral {x : Point d} (hx : x ∈ frontier D.carrier)
    {V : Set (Point d)} (ho : IsOpen V) (hxV : x ∈ V)
    {F : Point d → ℝ} (hc : ContinuousOn F (frontier D.carrier))
    (hz : ∀ φ : Point d → ℝ, ContDiff ℝ ∞ φ → tsupport φ ⊆ V →
      (∫ y, φ y * F y ∂D.surface) = 0) : F x = 0 := by
  obtain ⟨χ,W,hχ,_,hs,_,_,hw,h1⟩ :=
    smooth_plateau isCompact_singleton ho (singleton_subset_iff.mpr hxV)
  have he : ∀ᵐ y ∂D.surface, χ y * F y = 0 := by
    apply ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (integrable_on_support D.compact_boundary D.ae_boundary
        (hχ.continuous.continuousOn.mul hc)).locallyIntegrable
    intro φ hφ _
    simpa only [Pi.mul_apply,smul_eq_mul,mul_assoc] using
      hz (φ * χ) (hφ.mul hχ) (tsupport_mul_subset_right.trans hs)
  have hc' : ContinuousOn (fun y => χ y * F y) (frontier D.carrier) :=
    hχ.continuous.continuousOn.mul hc
  by_contra hn
  have hn' : χ x * F x ≠ 0 := by rwa [h1 x (hw (mem_singleton _)),one_mul]
  have hf := (hc' x hx).tendsto.eventually (isOpen_ne.mem_nhds hn')
  rw [eventually_nhdsWithin_iff] at hf
  obtain ⟨U, hU, hO, hu⟩ := mem_nhds_iff.mp hf
  have hp : D.IsPatch (frontier D.carrier ∩ U) := ⟨⟨x,hx,hu⟩,U,hO,rfl⟩
  exact hp.surface_pos.ne' (measure_mono_null
    (show frontier D.carrier ∩ U ⊆ {y | ¬ χ y * F y = 0} from
      fun y hy => hU hy.2 hy.1) (ae_iff.mp he))

variable (D)

theorem testVelocity_coord (ψ : 𝓓(D.region, ℝ))
    {g : List (Fin d) → D.Bulk ℝ}
    (hg : D.GradTower g) (he : g [] = (D.neumann (D.testScalar ψ)).val.fst)
    {x : Point d} (hx : x ∈ closure D.carrier) (i : Fin d) :
    D.testVelocity ψ x i = D.highRep (g [i]) x := by
  have h : ⟪D.testVelocity ψ x,axis i⟫ = D.highRep (g [i]) x := by
    rw [testVelocity,inner_gradientWithin_left,testPotential,← he]
    exact hg.highRep_axis [] hx i
  simpa [axis,EuclideanSpace.inner_single_right] using h

theorem testVelocity_ae (ψ : 𝓓(D.region, ℝ)) :
    D.testVelocity ψ =ᵐ[D.bulk] D.vectorize (D.neumann (D.testScalar ψ)).val.snd := by
  obtain ⟨g,he,hg⟩ := D.neumann_all ψ.contDiff (D.testScalar_ae ψ)
  have hq : D.HasGrad (g []) (D.neumann (D.testScalar ψ)).val.snd := by
    rw [he]
    exact (D.neumann _).property
  rw [hq.unique (hg [])]
  filter_upwards [ae_restrict_mem D.isOpen.measurableSet,
    D.vectorize_ae (WithLp.toLp 2 (fun i => g [i])),
    eventually_all.mpr (fun i => hg.highRep_ae [i])] with y hy hv ha
  apply PiLp.ext
  intro i
  rw [D.testVelocity_coord ψ hg he (subset_closure hy) i, hv i]
  exact ha i

theorem testVelocity_tangent (ψ : 𝓓(D.region, ℝ))
    {x : Point d} (hx : x ∈ frontier D.carrier) :
    ⟪D.normal x,D.testVelocity ψ x⟫ = 0 := by
  obtain ⟨g,he,hg⟩ := D.neumann_all ψ.contDiff (D.testScalar_ae ψ)
  obtain ⟨V,ho,hxV,h⟩ := hg.gauss_patch (frontier_subset_closure hx)
  refine wall_zero_of_integral hx ho hxV (D.normal_continuousOn.inner (𝕜 := ℝ)
    ((D.testVelocity_smooth ψ).continuousOn.mono frontier_subset_closure)) ?_
  intro φ hφ hs
  have hm : ∀ᵐ y ∂D.bulk, y ∈ closure D.carrier :=
    (ae_restrict_mem D.isOpen.measurableSet).mono fun _ hy => subset_closure hy
  have hw (i : Fin d) : Integrable (fun y =>
      φ y * ⟪D.normal y,axis i⟫ * D.highRep (g [i]) y) D.surface :=
    integrable_on_support D.compact_boundary D.ae_boundary
      ((hφ.continuous.continuousOn.mul
        (D.normal_continuousOn.inner (𝕜 := ℝ) continuousOn_const)).mul
        ((hg.highRep_continuousOn [i]).mono frontier_subset_closure))
  have h₁ (i : Fin d) : Integrable (fun y => φ y * D.highRep (g [i,i]) y) D.bulk :=
    integrable_on_support D.compact_closure hm
      (hφ.continuous.continuousOn.mul (hg.highRep_continuousOn [i,i]))
  have h₂ (i : Fin d) : Integrable
      (fun y => fderiv ℝ φ y (axis i) * D.highRep (g [i]) y) D.bulk :=
    integrable_on_support D.compact_closure hm
      (((hφ.continuous_fderiv (by simp)).clm_apply continuous_const).continuousOn.mul
        (hg.highRep_continuousOn [i]))
  have hL : (∫ y, φ y * ⟪D.normal y,D.testVelocity ψ y⟫ ∂D.surface) =
      ∑ i, ∫ y, φ y * ⟪D.normal y,axis i⟫ * D.highRep (g [i]) y ∂D.surface := by
    rw [← integral_finsetSum _ (fun i _ => hw i)]
    apply integral_congr_ae
    filter_upwards [D.ae_boundary] with y hy
    rw [Gauss.decompose,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by
      rw [D.testVelocity_coord ψ hg he (frontier_subset_closure hy),mul_assoc]
  have hR : (∑ i, ∫ y, φ y * D.highRep (g [i,i]) y ∂D.bulk) =
      ∫ y, φ y * D.centered (D.testScalar ψ) y ∂D.bulk := by
    rw [← integral_finsetSum _ (fun i _ => h₁ i), ← D.neumann_tower_sum hg he]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun i => g [i,i]),
      eventually_all.mpr (fun i => hg.highRep_ae [i,i])] with y hy ha
    rw [hy,Finset.sum_apply,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [ha i]
  have hG : (∑ i, ∫ y, fderiv ℝ φ y (axis i) * D.highRep (g [i]) y ∂D.bulk) =
      ∫ y, ⟪gradient φ y,D.vectorize (D.neumann (D.testScalar ψ)).val.snd y⟫ ∂D.bulk := by
    rw [← integral_finsetSum _ (fun i _ => h₂ i)]
    apply integral_congr_ae
    filter_upwards [hm,D.testVelocity_ae ψ] with y hy hv
    rw [← hv,Gauss.decompose]
    exact Finset.sum_congr rfl fun i _ => by
      rw [D.testVelocity_coord ψ hg he hy,inner_gradient_left]
  rw [hL]
  simp_rw [fun i => h φ hφ hs [i] i]
  rw [← Finset.mul_sum,Finset.sum_add_distrib,hR,hG,D.neumann_vectorize_weak _ hφ,
    add_neg_cancel,mul_zero]

theorem testPotential_normal (ψ : 𝓓(D.region, ℝ)) {x : Point d} (hx : x ∈ frontier D.carrier) :
    fderivWithin ℝ (D.testPotential ψ) (closure D.carrier) x (D.normal x) = 0 := by
  rw [← inner_gradientWithin_left,real_inner_comm]
  exact D.testVelocity_tangent ψ hx

end NavierStokes.Domain
