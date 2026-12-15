module

public import NavierStokes.Pressure.GlobalInverse
public import NavierStokes.Pressure.TestPathSpace
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-!
# Spatial test primitives and constants of zero weak gradient

A time cutoff equal to one at the origin specializes the compact cylinder
divergence inverse to a spatial inverse, with a fixed unit-mass correction.
-/

@[expose] public section

namespace NavierStokes.Domain

noncomputable section

open NavierStokes.Pressure Set MeasureTheory TopologicalSpace Filter
open scoped ContDiff Distributions

variable {d : ℕ} {D : Domain d}

theorem spatial_primitive (A : Cell D) (f : 𝓓(D.region, ℝ)) :
    ∃ X : Fin d → 𝓓(D.region, ℝ), ∀ x,
      ∑ i, (TestFunction.lineDerivCLM ℝ (axis i) (X i) : 𝓓(D.region, ℝ)) x = f x - A.ρ x * (∫ y, f y) := by
  obtain ⟨χ,V,hχ,hc,hs,_,_,hV,he⟩ := smooth_plateau (isCompact_singleton (x := (0:ℝ)))
    (U := Ioo (-1) 1) isOpen_Ioo (singleton_subset_iff.mpr (by constructor <;> norm_num))
  have h0 := he 0 (hV (mem_singleton _))
  let K : Compacts (SpaceTime d) := ⟨tsupport χ ×ˢ tsupport f, hc.isCompact.prod f.hasCompactSupport⟩
  have hK : (K : Set (SpaceTime d)) ⊆ D.cylinder (-1) 1 := prod_mono hs f.tsupport_subset
  let g : 𝓓_{K}(SpaceTime d, ℝ) := .of_support_subset
    ((hχ.comp contDiff_fst).mul (f.contDiff.comp contDiff_snd)) (by
      intro p hp
      exact ⟨subset_tsupport _ (fun h => hp (by simp [h])),
        subset_tsupport _ (fun h => hp (by simp [h]))⟩)
  obtain ⟨L,hL⟩ := divergence_inverse A hK
  refine ⟨fun i => spatialTest (L i g) 0,fun x => ?_⟩
  simp_rw [spatialTest_dx]
  change (∑ i, Domain.dx i (L i g) (0,x)) = _
  rw [hL]
  change χ 0 * f x - A.ρ x * (∫ y, χ 0 * f y) = _
  simp [h0]

theorem spatial_divergence_inverse (f : 𝓓(D.region, ℝ)) (hm : (∫ y, f y) = 0) :
    ∃ X : Fin d → 𝓓(D.region, ℝ), ∀ x, (∑ i, fderiv ℝ (X i) x (axis i)) = f x := by
  obtain ⟨x,hx⟩ := D.connected.nonempty
  obtain ⟨A,_⟩ := cell_at hx
  obtain ⟨X,hX⟩ := spatial_primitive A f
  refine ⟨X,fun y => ?_⟩
  have he (i) : fderiv ℝ (X i) y (axis i) =
      (TestFunction.lineDerivCLM ℝ (axis i) (X i) : 𝓓(D.region, ℝ)) y := by
    rw [TestFunction.lineDerivCLM_apply_of_le le_top,
      ((X i).contDiff.differentiable (by simp) y).lineDeriv_eq_fderiv]
  simp only [he,hX,hm,mul_zero,sub_zero]

theorem HasGrad.constant_of_zero {u : D.Bulk ℝ} (hu : D.HasGrad u 0) :
    ∃ c : ℝ, ⇑u =ᵐ[D.bulk] fun _ => c := by
  obtain ⟨x,hx⟩ := D.connected.nonempty
  obtain ⟨A,_⟩ := cell_at hx
  let ρ : 𝓓(D.region, ℝ) := ⟨A.ρ,A.ρ.contDiff,A.ρ.hasCompactSupport,
    A.ρ.tsupport_subset.trans A.subset⟩
  let c := D.toDistribution u ρ
  have h (f : 𝓓(D.region, ℝ)) : D.toDistribution u f = (∫ y, f y) * c := by
    obtain ⟨X,hX⟩ := spatial_primitive A f
    have he : (∑ i, TestFunction.lineDerivCLM ℝ (axis i) (X i)) =
        f - (∫ y, f y) • ρ := by
      ext y
      simp only [sum_apply,hX,FunLike.coe_sub,FunLike.coe_smul,Pi.sub_apply,Pi.smul_apply,
        smul_eq_mul]
      exact congrArg (f y - ·) (mul_comm _ _)
    have hz (i : Fin d) : D.toDistribution u (TestFunction.lineDerivCLM ℝ (axis i) (X i)) = 0 := by
      have h' := DFunLike.congr_fun (hu i) (X i)
      rw [Distribution.lineDerivCLM_apply, PiLp.zero_apply,map_zero,
        zero_apply,neg_eq_zero] at h'
      exact h'
    have hh := congrArg (D.toDistribution u) he
    rw [map_sum,map_sub,map_smul,Finset.sum_eq_zero (fun i _ => hz i)] at hh
    exact sub_eq_zero.mp hh.symm
  refine ⟨c,?_⟩
  have hi : LocallyIntegrableOn (⇑u) D.carrier D.bulk :=
    ((Lp.memLp u).locallyIntegrable (by norm_num)).locallyIntegrableOn _
  have H : ∀ᵐ y ∂D.bulk, y ∈ D.carrier → u y - c = 0 := by
    apply D.isOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (hi.sub ((continuous_const (y := c)).locallyIntegrable.locallyIntegrableOn _))
    intro g hg hc hs
    let φ : 𝓓(D.region, ℝ) := ⟨g,hg,hc,hs⟩
    have he := h φ
    rw [← D.testPairing_apply,D.testPairing_integral] at he
    have ht : Integrable (fun x => g x • u x) D.bulk :=
      memLp_one_iff_integrable.mp ((D.test_memLp φ).smul (Lp.memLp u))
    have hi' : Integrable g D.bulk := (hg.continuous.integrable_of_hasCompactSupport hc).restrict
    simp only [Pi.sub_apply,smul_sub]
    change (∫ x, g x • u x - g x * c ∂D.bulk) = 0
    rw [integral_sub ht (hi'.mul_const c),sub_eq_zero]
    refine he.trans ?_
    change (∫ y, g y) * c = ∫ y in D.carrier, g y * c
    rw [integral_mul_const,setIntegral_eq_integral_of_forall_compl_eq_zero]
    exact fun y hy => image_eq_zero_of_notMem_tsupport fun h => hy (hs h)
  filter_upwards [H,ae_restrict_mem D.isOpen.measurableSet] with y h hy using sub_eq_zero.mp (h hy)

end
end NavierStokes.Domain
