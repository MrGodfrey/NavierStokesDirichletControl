module

public import NavierStokes.Stokes.PressureGradient
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-! # The variational load fixes both divergence and normal trace -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ContDiff RealInnerProductSpace Distributions

namespace NavierStokes.Domain

variable {d : ℕ} [NeZero d] {D : Domain d}

theorem HasTrace.divergence_and_normal {u : D.Velocity} {g : D.Derivs (Point d)}
    {a : D.Wall (Point d)} (ht : D.HasTrace u a) (hg : D.HasGrad u g) {f : D.Bulk ℝ}
    (hw : ∀ φ : Point d → ℝ, ContDiff ℝ ∞ φ →
      (∫ x, ⟪gradient φ x,u x⟫ ∂D.bulk) = -(∫ x, φ x * f x ∂D.bulk)) :
    D.traceDerivs g = f ∧ D.componentWall a = 0 := by
  have hgreen {φ : Point d → ℝ} (hφ : ContDiff ℝ ∞ φ) :
      (∫ x, φ x * ⟪D.normal x,a x⟫ ∂D.surface) =
        (Area.surfaceScale d : ℝ) * ((∫ x, φ x * D.traceDerivs g x ∂D.bulk) -
          ∫ x, φ x * f x ∂D.bulk) := by
    have he : (∫ x, φ x * D.traceDerivs g x ∂D.bulk) =
        ∫ x, φ x * Gauss.weakDiv D g x ∂D.bulk := by
      apply integral_congr_ae
      filter_upwards [D.traceDerivs_ae g] with x hx
      rw [hx]
    rw [ht.green hφ hg,hw φ hφ,he,sub_eq_add_neg]
  have hd : D.traceDerivs g = f := by
    apply D.toDistribution_injective
    ext φ
    rw [← D.testPairing_apply, ← D.testPairing_apply,D.testPairing_integral,D.testPairing_integral]
    have h0 : (∫ x, φ x * ⟪D.normal x,a x⟫ ∂D.surface) = 0 := by
      apply integral_eq_zero_of_ae
      filter_upwards [D.ae_boundary] with x hx
      have hxD : x ∉ D.carrier := fun h => hx.2 (D.isOpen.interior_eq.symm ▸ h)
      exact mul_eq_zero_of_left (φ.zero_on_compl hxD) _
    rw [hgreen φ.contDiff] at h0
    exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left
      (NNReal.coe_ne_zero.mpr (Area.surfaceScale_pos d).ne'))
  refine ⟨hd,Lp.ext ?_⟩
  refine EventuallyEq.trans ?_ (Lp.coeFn_zero ℝ 2 D.surface).symm
  apply ae_eq_zero_of_integral_contDiff_smul_eq_zero
    ((Lp.memLp _).integrable (by norm_num)).locallyIntegrable
  intro φ hφ _
  have h := hgreen hφ
  rw [hd,sub_self,mul_zero] at h
  refine (integral_congr_ae ?_).trans h
  filter_upwards [D.componentWall_ae a] with x hx
  rw [hx,real_inner_comm,smul_eq_mul]

variable (D)

theorem neumann_zero_normal (f : D.Bulk ℝ) {a : D.Wall (Point d)}
    (ht : D.HasTrace (D.vectorize (D.neumann f).val.snd) a) :
    D.componentWall a = 0 := by
  obtain ⟨g,hg⟩ := ht.h1
  exact (ht.divergence_and_normal hg (f := D.centered f)
    (fun _ hφ => D.neumann_vectorize_weak f hφ)).2

theorem neumann_divergence (f : D.Bulk ℝ) {g : D.Derivs (Point d)}
    (hg : D.HasGrad (D.vectorize (D.neumann f).val.snd) g) :
    D.traceDerivs g = D.centered f := by
  obtain ⟨a,ha⟩ := hg.exists_trace
  have ht : D.HasTrace (D.vectorize (D.neumann f).val.snd) a := ⟨g,hg,ha⟩
  exact (ht.divergence_and_normal hg (f := D.centered f)
    (fun _ hφ => D.neumann_vectorize_weak f hφ)).1

end NavierStokes.Domain
