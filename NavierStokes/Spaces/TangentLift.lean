module

public import NavierStokes.Spaces.TangentAverage
public import NavierStokes.Spaces.TangentOperator
public import NavierStokes.Spaces.SchurKernel
import Mathlib.Tactic.FieldSimp

/-!
# The smooth scalar lifting

We use the averaging formula on smooth inputs. A linear projection onto the
smooth functions defines a total linear map with the same smooth restriction.
The Sobolev estimate is only asserted on that restriction.
-/

@[expose] public section

open Set Metric MeasureTheory Filter NavierStokes.Pressure
open scoped RealInnerProductSpace ContDiff

namespace NavierStokes.Domain.TangentRadius

noncomputable section

variable {d : ℕ} {D : Domain d} (R : D.TangentRadius)
  {k f : Point d → ℝ}

def lift (k f : Point d → ℝ) (x : Point d) : ℝ :=
  R.ε⁻¹ * (R.r x * R.average (fun _ => k) f x)

theorem lift_compact (k f : Point d → ℝ) : HasCompactSupport (R.lift k f) :=
  HasCompactSupport.mul_left (HasCompactSupport.mul_right R.compact)

theorem lift_zero (k f : Point d → ℝ) (x : Point d) (hx : x ∈ frontier D.carrier) :
    R.lift k f x = 0 := by simp [lift,R.zero x hx]

theorem lift_smooth (hk : ContDiff ℝ ∞ k) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (R.lift k f) :=
  contDiff_const.mul (R.smooth.mul (R.average_smooth (hk.comp contDiff_snd) hf))

theorem lift_deriv (hk : ContDiff ℝ ∞ k) (hf : ContDiff ℝ ∞ f) (x v : Point d) :
    fderiv ℝ (R.lift k f) x v = R.ε⁻¹ * (R.r x * fderiv ℝ (R.average (fun _ => k) f) x v +
      R.average (fun _ => k) f x * fderiv ℝ R.r x v) := by
  have hg := R.average_smooth (K := fun _ => k) (hk.comp contDiff_snd) hf
  have hr := R.smooth.differentiable (by simp) x
  have hd := hg.differentiable (by simp) x
  change fderiv ℝ (R.ε⁻¹ • (R.r * R.average (fun _ => k) f)) x v = _
  rw [fderiv_const_smul (hr.mul hd),fderiv_mul hr hd]
  simp [mul_add]

theorem lift_boundary (hk : ContDiff ℝ ∞ k) (hm : (∫ y in ballSet d, k y) = 1)
    (hf : ContDiff ℝ ∞ f) (x : Point d) (hx : x ∈ frontier D.carrier) (v : Point d) :
    fderiv ℝ (R.lift k f) x v = ⟪D.normal x,v⟫ * f x := by
  have ha : R.average (fun _ => k) f x = f x := by
    simp [average,sample,phi,R.zero x hx,integral_mul_const,hm]
  rw [R.lift_deriv hk hf]
  simp [ha,R.zero x hx,R.deriv x hx]
  have := R.pos
  field_simp

theorem sample_int (hk : Continuous k) (hf : Continuous f) (x : Point d) :
    IntegrableOn (fun y => k y * f (R.phi y x)) (ballSet d) :=
  (hk.mul (hf.comp (R.continuous_phi.comp
    (continuous_const.prodMk continuous_id)))).continuousOn.integrableOn_compact ballCompact

theorem linear_lift (hk : ContDiff ℝ ∞ k) :
    ∃ T : (Point d → ℝ) →ₗ[ℝ] (Point d → ℝ),
      (∀ f, HasCompactSupport (T f)) ∧ (∀ f, ∀ x ∈ frontier D.carrier, T f x = 0) ∧
      ∀ {f}, ContDiff ℝ ∞ f → T f = R.lift k f := by
  let S : Submodule ℝ (Point d → ℝ) :=
    { carrier := {f | ContDiff ℝ ∞ f}
      add_mem' := fun {f g} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) => hf.add hg
      zero_mem' := show ContDiff ℝ ∞ (fun _ : Point d => (0:ℝ)) from contDiff_const
      smul_mem' := fun a _ (hf : ContDiff ℝ ∞ _) => contDiff_const.smul hf }
  obtain ⟨P,hP⟩ := S.subtype.exists_leftInverse_of_injective S.ker_subtype
  let F : S →ₗ[ℝ] (Point d → ℝ) :=
    { toFun := fun f => R.lift k f
      map_add' := by
        intro f g
        have hf : ContDiff ℝ ∞ f.val := f.property
        have hg : ContDiff ℝ ∞ g.val := g.property
        funext x
        simp only [lift,average,sample,Submodule.coe_add,Pi.add_apply,mul_add]
        rw [integral_add (R.sample_int hk.continuous hf.continuous x)
          (R.sample_int hk.continuous hg.continuous x),mul_add,mul_add]
      map_smul' := by
        intro a f
        funext x
        simp only [lift,average,sample,Submodule.coe_smul_of_tower,Pi.smul_apply,
          RingHom.id_apply,smul_eq_mul]
        simp_rw [mul_left_comm (k _) a,integral_const_mul]
        ring }
  refine ⟨F.comp P,fun f => R.lift_compact k (P f), fun f => R.lift_zero k (P f),?_⟩
  intro f hf
  have he : P f = (⟨f,hf⟩ : S) := DFunLike.congr_fun hP (⟨f,hf⟩ : S)
  rw [LinearMap.comp_apply,he]
  rfl

end
end NavierStokes.Domain.TangentRadius
