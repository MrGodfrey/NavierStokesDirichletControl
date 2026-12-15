module

public import NavierStokes.Spaces.HighTangent
public import NavierStokes.Potential.Coefficient
public import NavierStokes.Stress.Smooth
import Mathlib.Tactic.Abel

/-!
# Differential algebra on scalar test functionals

Work in the algebraic dual of the test functions for the intermediate
calculations. L² classes and their derivatives enter via the ordinary
distributions on the open domain.
-/

@[expose] public section

open Set MeasureTheory NavierStokes.Stress
open scoped Distributions ContDiff

noncomputable section

namespace NavierStokes.Domain.High

variable {d : ℕ} (D : Domain d)

abbrev Dist := 𝓓(D.region, ℝ) →ₗ[ℝ] ℝ

abbrev Coeff (d : ℕ) := Smooth (Point d)

def ofL2 : D.Bulk ℝ →ₗ[ℝ] Dist D where
  toFun u := ⟨⟨fun φ => D.toDistribution u φ,fun φ ψ => map_add _ φ ψ⟩,
    fun c φ => map_smul _ c φ⟩
  map_add' u v := by ext φ; exact DFunLike.congr_fun (map_add D.toDistribution u v) φ
  map_smul' c u := by ext φ; exact DFunLike.congr_fun (map_smul D.toDistribution c u) φ

theorem ofL2_apply (u : D.Bulk ℝ) (φ : 𝓓(D.region, ℝ)) :
    ofL2 D u φ = D.toDistribution u φ := rfl

theorem ofL2_injective : Function.Injective (ofL2 D) := by
  intro u v h
  apply D.toDistribution_injective
  ext φ
  exact DFunLike.congr_fun h φ

variable {D}

def deriv (i : Fin d) : Dist D →ₗ[ℝ] Dist D where
  toFun T := -(T.comp (D.testPartial i).toLinearMap)
  map_add' T U := by ext φ; simp [add_comm]
  map_smul' c T := by ext φ; simp

theorem deriv_apply (i : Fin d) (T : Dist D) (φ : 𝓓(D.region, ℝ)) :
    deriv i T φ = -T (D.testPartial i φ) := rfl

theorem deriv_ofL2_iff (i : Fin d) (u v : D.Bulk ℝ) :
    deriv i (ofL2 D u) = ofL2 D v ↔
      Distribution.lineDerivCLM (axis i) (D.toDistribution u) = D.toDistribution v := by
  constructor <;> intro h <;> ext φ <;> exact DFunLike.congr_fun h φ

theorem deriv_ofH1 (i : Fin d) (u : D.ScalarH1) :
    deriv i (ofL2 D u.val.fst) = ofL2 D (u.val.snd i) :=
  (deriv_ofL2_iff _ _ _).mpr ((show D.HasGrad u.val.fst u.val.snd from u.property) i)

def testCoeff (φ : 𝓓(D.region, ℝ)) : Coeff d := ⟨φ,φ.contDiff⟩

theorem testCoeff_partial (φ : 𝓓(D.region, ℝ)) (i : Fin d) :
    testCoeff (D.testPartial i φ) = Smooth.D (axis i) (testCoeff φ) := by
  apply Smooth.ext
  intro x
  change D.testPartial i φ x = fderiv ℝ φ x (axis i)
  rw [testPartial,TestFunction.lineDerivCLM_apply_of_le le_top,
    (φ.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv]

theorem testCoeff_injective : Function.Injective (testCoeff (D := D)) := by
  intro φ ψ h
  exact TestFunction.ext fun x => congrArg (Smooth.ev x) h

theorem deriv_comm (i j : Fin d) (T : Dist D) :
    deriv i (deriv j T) = deriv j (deriv i T) := by
  ext φ
  simp only [deriv_apply,neg_neg]
  apply congrArg T
  apply testCoeff_injective
  rw [testCoeff_partial,testCoeff_partial,testCoeff_partial,testCoeff_partial,Smooth.D_comm]

def laplace : Dist D →ₗ[ℝ] Dist D :=
  ∑ i : Fin d, (deriv (D := D) i).comp (deriv i)

theorem laplace_eq (T : Dist D) : laplace T = ∑ i, deriv i (deriv i T) := by
  simp [laplace,LinearMap.sum_apply]

theorem laplace_ofL2 {u f : D.Bulk ℝ}
    (h : ∀ φ, D.toDistribution u (D.testLaplace φ) = D.toDistribution f φ) :
    laplace (ofL2 D u) = ofL2 D f := by
  ext φ
  simp only [laplace_eq,LinearMap.sum_apply,deriv_apply,neg_neg,ofL2_apply,← h φ,
    testLaplace,map_sum]

def testMul (a : Coeff d) : 𝓓(D.region, ℝ) →ₗ[ℝ] 𝓓(D.region, ℝ) where
  toFun φ := ⟨a.val * φ,(Smooth.regular a).mul φ.contDiff,φ.hasCompactSupport.mul_left,
    tsupport_mul_subset_right.trans φ.tsupport_subset⟩
  map_add' φ ψ := by
    ext x
    change a.val x * (φ x + ψ x) = _
    exact mul_add _ _ _
  map_smul' c φ := by
    ext x
    change a.val x * (c * φ x) = c * (a.val x * φ x)
    exact mul_left_comm _ _ _

theorem testMul_apply (a : Coeff d) (φ : 𝓓(D.region, ℝ)) (x : Point d) :
    testMul a φ x = a.val x * φ x := rfl

def mul (a : Coeff d) : Dist D →ₗ[ℝ] Dist D where
  toFun T := T.comp (testMul a)
  map_add' T U := by ext φ; rfl
  map_smul' c T := by ext φ; rfl

theorem mul_apply (a : Coeff d) (T : Dist D) (φ : 𝓓(D.region, ℝ)) :
    mul a T φ = T (testMul a φ) := rfl

theorem deriv_mul (i : Fin d) (a : Coeff d) (T : Dist D) :
    deriv i (mul a T) = mul a (deriv i T) + mul (Smooth.D (axis i) a) T := by
  have h (φ : 𝓓(D.region, ℝ)) : D.testPartial i (testMul a φ) =
      testMul (Smooth.D (axis i) a) φ + testMul a (D.testPartial i φ) := by
    apply testCoeff_injective
    rw [testCoeff_partial,show testCoeff (testMul a φ) = a * testCoeff φ from rfl,
      Smooth.D_mul,← testCoeff_partial]
    rfl
  ext φ
  rw [deriv_apply,mul_apply,LinearMap.add_apply,mul_apply,mul_apply,deriv_apply,h,map_add]
  abel

theorem mul_one (T : Dist D) : mul 1 T = T := by
  ext φ
  rw [mul_apply]
  apply congrArg T
  exact TestFunction.ext fun x => one_mul _

theorem mul_mul (a b : Coeff d) (T : Dist D) : mul (a*b) T = mul a (mul b T) := by
  ext φ
  simp only [mul_apply]
  apply congrArg T
  ext x
  change (a.val x * b.val x) * φ x = b.val x * (a.val x * φ x)
  rw [mul_comm (a.val x),mul_assoc]

theorem mul_commute (a b : Coeff d) (T : Dist D) : mul a (mul b T) = mul b (mul a T) := by
  rw [← mul_mul,mul_comm,mul_mul]

theorem mul_sub (a b : Coeff d) (T : Dist D) : mul (a-b) T = mul a T - mul b T := by
  ext φ
  rw [mul_apply,LinearMap.sub_apply,mul_apply,mul_apply,← map_sub]
  apply congrArg T
  exact TestFunction.ext fun x => sub_mul _ _ _

theorem mul_sum (a : Fin d → Coeff d) (T : Dist D) :
    mul (∑ i, a i) T = ∑ i, mul (a i) T := by
  ext φ
  simp only [mul_apply,LinearMap.sum_apply,← map_sum]
  apply congrArg T
  ext x
  change Smooth.ev x (∑ i, a i) * φ x = _
  rw [map_sum,Finset.sum_mul,sum_apply]
  rfl

def coeffL2 (D : Domain d) (a : Coeff d) : D.Bulk ℝ →L[ℝ] D.Bulk ℝ :=
  D.mulFamily (f := fun (_ : ℝ) => a.val) ((Smooth.regular a).comp contDiff_snd) 0

theorem coeffL2_ae (a : Coeff d) (u : D.Bulk ℝ) :
    ⇑(coeffL2 D a u) =ᵐ[D.bulk] fun x => a.val x * u x :=
  D.mulFamily_ae (f := fun (_ : ℝ) => a.val) ((Smooth.regular a).comp contDiff_snd) 0 u

theorem mul_ofL2 (a : Coeff d) (u : D.Bulk ℝ) :
    mul a (ofL2 D u) = ofL2 D (coeffL2 D a u) := by
  ext φ
  rw [mul_apply,ofL2_apply,ofL2_apply,← D.testPairing_apply,← D.testPairing_apply,
    D.testPairing_integral,D.testPairing_integral]
  apply integral_congr_ae
  filter_upwards [coeffL2_ae a u] with x hx
  rw [hx,testMul_apply,smul_eq_mul,smul_eq_mul,mul_comm (a.val x),mul_assoc]

end NavierStokes.Domain.High
