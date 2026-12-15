module

public import NavierStokes.Three.Compact
public import NavierStokes.Three.Estimate
import Mathlib.Tactic.Module

/-! The pressure-corrected self-interaction of the harmonic companion is zero.
Thus its full square may be kept in the oscillatory covariance. -/

@[expose] public section

open Set Filter MeasureTheory
open scoped RealInnerProductSpace Distributions ContDiff
noncomputable section

namespace NavierStokes.Three

open Domain Stress.External.Rigid

variable {D : Domain 3} {Q : Set (Point 3)} {ι J : Type}

open Linear Linear.Smoothing Real

variable {a b δ A B : ℝ} {k : ℕ}

open Stress Stress.Line Stress.Osc

open scoped Topology

namespace Exterior

variable (M : Exterior D Q ι) (T : D.TubeWidth) (δ : ℝ) (i : ι × Bool)

def ψ : Point 3 → ℝ :=
  (D.extend_closure (T.harmonic_smooth (M.load i).smooth.contDiffOn)).choose

theorem ψ_smooth : ContDiff ℝ ∞ (M.ψ T i) :=
  (D.extend_closure (T.harmonic_smooth (M.load i).smooth.contDiffOn)).choose_spec.1

theorem ψ_eq {x : Point 3} (hx : x ∈ closure D.carrier) :
    gradient (M.ψ T i) x = M.b T i x := by
  have he : EqOn (T.harmonic (M.flux i)) (M.ψ T i) (closure D.carrier) :=
    (D.extend_closure (T.harmonic_smooth (M.load i).smooth.contDiffOn)).choose_spec.2.2
  rw [b,← T.harmonic_gradient (M.load i).smooth.contDiffOn hx,gradientWithin,
    fderivWithin_congr' he hx,fderivWithin_eq_fderiv (D.uniqueDiffOn_closure _ hx)
      ((M.ψ_smooth T i).differentiable (by simp) x)]
  rfl

def base : Point 3 → Point 3 := M.A i + δ • gradient (M.ψ T i)

theorem base_smooth : ContDiff ℝ ∞ (M.base T δ i) :=
  (M.smooth i).add ((grad_regular (M.ψ_smooth T i)).const_smul δ)

theorem base_eq {x : Point 3} (hx : x ∈ closure D.carrier) :
    M.base T δ i x = M.A i x + δ • M.b T i x := by
  rw [base,Pi.add_apply,Pi.smul_apply,M.ψ_eq T i hx]

theorem base_mean {x : Point 3} (hx : x ∈ D.carrier) :
    Domain.meanForce (M.base T δ i) x = Domain.meanForce (M.A i) x +
      δ • Domain.crossForce (M.A i) (M.b T i) x := by
  let B := gradient (M.ψ T i)
  have hs : ContDiff ℝ ∞ B := grad_regular (M.ψ_smooth T i)
  have hz : Domain.crossForce B B x = 0 := by
    have hn := symmetric_gradient (x := x) (M.ψ_smooth T i).contDiffAt (Filter.EventuallyEq.refl _ _)
    exact crossForce_zero (hs.differentiable (by simp) x) (hs.differentiable (by simp) x) hn hn
  have he : B =ᶠ[𝓝 x] M.b T i :=
    by filter_upwards [D.isOpen.mem_nhds hx] with y hy; exact M.ψ_eq T i (subset_closure hy)
  have hc : Domain.crossForce (M.A i) (M.b T i) x = Domain.crossForce (M.A i) B x := by
    have hh : (fun y => ⟪M.A i y,B y⟫) =ᶠ[𝓝 x] fun y => ⟪M.A i y,M.b T i y⟫ :=
      he.mono fun y hy => by dsimp; rw [hy]
    rw [Domain.crossForce,Domain.crossForce,he.fderiv_eq,he.eq_of_nhds,
      gradient,gradient,hh.fderiv_eq]
  let V : Bool → Point 3 → Point 3 := fun j => if j then B else M.A i
  let c : Bool → ℝ := fun j => if j then δ else 1
  have hv (j) : ContDiff ℝ ∞ (V j) := by cases j; exact M.smooth i; exact hs
  have hbase : M.base T δ i = Osc.synthesis c V := by
    funext y
    simp [base,Osc.synthesis,c,V,B,add_comm]
  rw [hc,hbase,Domain.meanForce,Domain.meanForce,crossForce_square c hv]
  simp only [Fintype.sum_bool,c,V,ite_true,Bool.false_eq_true,ite_false,hz,smul_zero,
    crossForce_symm B (M.A i)]
  module

theorem base_divFree {u : D.Velocity} (r : ℝ) (hu : ⇑u =ᵐ[D.bulk] r • M.base T δ i) :
    D.DivFree u := by
  apply (Gauss.solenoidal_iff D u D.carrier).mpr
  intro φ hφ _ hφs
  have aux {V : Point 3 → Point 3} (hv : D.SmoothSolenoidal V) :
      (∫ x, fderiv ℝ φ x (V x) ∂D.bulk) = 0 := by
    have h := hv.transport hφ.contDiffOn
    apply (mul_eq_zero.mp (h.symm.trans (integral_eq_zero_of_ae ?_))).resolve_left
      (NNReal.coe_ne_zero.mpr (Area.surfaceScale_pos 3).ne')
    filter_upwards [D.ae_boundary] with x hx
    have hz : x ∉ tsupport φ := fun hx' => hx.2 (D.isOpen.interior_eq.symm ▸ hφs hx')
    rw [image_eq_zero_of_notMem_tsupport hz,zero_mul]
    rfl
  have ha := (D.waveVelocity_potential (axis 2) (M.H i)).solenoidal
  have hb := T.repair_solenoidal (M.load i).smooth.contDiffOn (M.load i).flux
  let A := D.waveVelocity (axis 2) (M.H i)
  let B := M.b T i
  have he : (fun x => ⟪gradient φ x,u x⟫) =ᵐ[D.bulk] fun x =>
      r * (fderiv ℝ φ x (A x) + δ * fderiv ℝ φ x (B x)) := by
    filter_upwards [hu,ae_restrict_mem D.isOpen.measurableSet] with x hx hx'
    rw [hx,Pi.smul_apply,M.base_eq T δ i (subset_closure hx'),
      M.velocity i (subset_closure hx'),inner_gradient_left,map_smul,map_add,map_smul]
    rfl
  rw [integral_congr_ae he]
  dsimp only [A,B,b]
  rw [integral_const_mul,
    integral_add (bulk_deriv_int hφ.contDiffOn ha.smooth.continuousOn)
      ((bulk_deriv_int hφ.contDiffOn hb.smooth.continuousOn).const_mul _),
    integral_const_mul]
  change r * ((∫ x, fderiv ℝ φ x (D.waveVelocity (axis 2) (M.H i) x) ∂D.bulk) +
    δ * ∫ x, fderiv ℝ φ x (T.repair (M.flux i) x) ∂D.bulk) = 0
  rw [aux ha,aux hb,mul_zero,add_zero,mul_zero]

end Exterior

end NavierStokes.Three
