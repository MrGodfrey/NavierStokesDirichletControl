module

public import NavierStokes.Linear.Existence
public import NavierStokes.Strong.Response
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Linear drift acting on the space of Stokes data

The operator is jointly continuous in the continuous coefficient and
the data (initial value, forcing). This permits smooth changes of clock
even for non-autonomous equations.
-/

@[expose] public section

open Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology
noncomputable section

namespace NavierStokes.Linear

open Strong Stokes

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {i : V →L[ℝ] H} {a b : ℝ} (A : LinearFlow i a b)

theorem drift_bound (B : C(Icc a b,V →L[ℝ] H)) (y : Data V H a b) :
    ∃ f : Force H a b, (∀ᵐ t ∂timeMeasure a b, f t = path A.ordered B t (A.velocity y t)) ∧
      ‖f‖ ≤ 2 * Real.sqrt (b-a) * ‖B‖ * ‖y‖ := by
  obtain ⟨f,hf,h⟩ := norm_dominated A.ordered y.2 le_rfl
    (show 0 ≤ ‖B‖ * (2 * ‖y‖) by positivity)
    ((path_continuous A.ordered B).clm_apply (A.continuous y)).aestronglyMeasurable (by
      filter_upwards with t
      rw [zero_mul,zero_add]
      exact ((path A.ordered B t).le_opNorm _).trans
        (mul_le_mul (path_bound _ _ _) (A.velocity_le _ _) (norm_nonneg _) (norm_nonneg B)))
  exact ⟨f,hf,h.trans_eq (by ring)⟩

private theorem bundle {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (F : X → Y → Z) (C : ℝ) (h : ∀ x y, ‖F x y‖ ≤ C*‖x‖*‖y‖)
    (h₁ : ∀ x y z, F (x+y) z = F x z + F y z)
    (h₂ : ∀ (c : ℝ) x z, F (c • x) z = c • F x z)
    (h₃ : ∀ x y z, F x (y+z) = F x y + F x z)
    (h₄ : ∀ (c : ℝ) x z, F x (c • z) = c • F x z) :
    ∃ L : X →L[ℝ] Y →L[ℝ] Z, ∀ x y, L x y = F x y :=
  ⟨(LinearMap.mk₂ ℝ F h₁ h₂ h₃ h₄).mkContinuous₂ C h,fun _ _ => rfl⟩

theorem exists_drift :
    ∃ L : C(Icc a b,V →L[ℝ] H) →L[ℝ] Data V H a b →L[ℝ] Force H a b,
      ∀ B y, ∀ᵐ t ∂timeMeasure a b, L B y t = path A.ordered B t (A.velocity y t) := by
  choose F hF hn using drift_bound A
  have h₁ (B C z) : F (B+C) z = F B z + F C z := by
    apply Lp.ext
    filter_upwards [hF (B+C) z,hF B z,hF C z,Lp.coeFn_add (F B z) (F C z)] with t ht hB hC he
    rw [he,Pi.add_apply,ht,hB,hC]
    rfl
  have h₂ (r : ℝ) (B z) : F (r • B) z = r • F B z := by
    apply Lp.ext
    filter_upwards [hF (r • B) z,hF B z,Lp.coeFn_smul r (F B z)] with t ht hB he
    rw [he,Pi.smul_apply,ht,hB]
    rfl
  have h₃ (B y z) : F B (y+z) = F B y + F B z := by
    apply Lp.ext
    filter_upwards [hF B (y+z),hF B y,hF B z,Lp.coeFn_add (F B y) (F B z)] with t ht hy hz he
    rw [he,Pi.add_apply,ht,hy,hz,A.add,map_add]
  have h₄ (r : ℝ) (B z) : F B (r • z) = r • F B z := by
    apply Lp.ext
    filter_upwards [hF B (r • z),hF B z,Lp.coeFn_smul r (F B z)] with t ht hz he
    rw [he,Pi.smul_apply,ht,hz,A.smul,map_smul]
  obtain ⟨L,hL⟩ := bundle (X := C(Icc a b,V →L[ℝ] H)) (Y := Data V H a b)
    (Z := Force H a b) F (2 * Real.sqrt (b-a)) hn h₁ h₂ h₃ h₄
  exact ⟨L,fun B z => by rw [hL]; exact hF B z⟩

def drift : C(Icc a b,V →L[ℝ] H) →L[ℝ] Data V H a b →L[ℝ] Force H a b :=
  (exists_drift A).choose

theorem drift_ae (B : C(Icc a b,V →L[ℝ] H)) (z : Data V H a b) :
    ∀ᵐ t ∂timeMeasure a b, drift A B z t = path A.ordered B t (A.velocity z t) :=
  (exists_drift A).choose_spec B z

def response : C(Icc a b,V →L[ℝ] H) →L[ℝ] Data V H a b →L[ℝ] Data V H a b :=
  (ContinuousLinearMap.compL ℝ (Data V H a b) (Force H a b) (Data V H a b)
    (ContinuousLinearMap.inr ℝ V _)).comp (drift A)

theorem response_apply (B : C(Icc a b,V →L[ℝ] H)) (y : Data V H a b) :
    response A B y = (0,drift A B y) := rfl

end NavierStokes.Linear
