module

public import NavierStokes.Observability.HeatCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

/-!
# Tangential integration by parts via coordinate rotations

The field ∂ⱼf eᵢ − ∂ᵢf eⱼ is solenoidal. Its wall integral
therefore vanishes. This recovers the tangential gradient square on
the wall without using local coordinates on the boundary.
-/

@[expose] public section

open Set MeasureTheory Filter InnerProductSpace
open scoped ContDiff Topology RealInnerProductSpace

noncomputable section

namespace NavierStokes.Observability.Heat

variable {d : ℕ} {D : Domain d}

variable {f g p η : Point d → ℝ}

/-- Coordinate derivative along an ambient orthonormal vector. -/
def dir (i : Fin d) (f : Point d → ℝ) (x : Point d) := fderiv ℝ f x (axis i)

theorem dir_smooth (hf : ContDiff ℝ ∞ f) (i : Fin d) :
    ContDiff ℝ ∞ (dir i f) :=
  (hf.fderiv_right (by simp)).clm_apply contDiff_const

theorem dir_comm (hf : ContDiff ℝ ∞ f) (i j : Fin d) (x : Point d) :
    dir i (dir j f) x = dir j (dir i f) x := by
  have H (k l : Fin d) : dir k (dir l f) x = hess f x (axis k) (axis l) := by
    unfold dir
    rw [hess_eq hf,fderiv_clm_apply ((hf.fderiv_right (m := ∞) (by simp)).differentiable
      (by simp) x) (differentiableAt_const _),fderiv_fun_const]
    simp
  rw [H,H,hess_comm hf]

/-- A divergence-free field supported in two coordinate directions. -/
def rotation (i j : Fin d) (f : Point d → ℝ) (x : Point d) :=
  dir j f x • axis i + (-dir i f x) • axis j

theorem rotation_smooth (hf : ContDiff ℝ ∞ f) (i j : Fin d) :
    ContDiff ℝ ∞ (rotation i j f) :=
  ((dir_smooth hf j).smul contDiff_const).add ((dir_smooth hf i).neg.smul contDiff_const)

theorem rotation_div (hf : ContDiff ℝ ∞ f) (i j : Fin d) (x : Point d) :
    div (rotation i j f) x = 0 := by
  have hi := dir_smooth hf i
  have hj := dir_smooth hf j
  change div ((fun y => dir j f y • axis i) + (fun y => -dir i f y • axis j)) x = 0
  erw [div_add (hj.smul (contDiff_const (c := axis i))) (hi.neg.smul (contDiff_const (c := axis j)))]
  change div (fun y => dir j f y • axis i) x + div (fun y => -dir i f y • axis j) x = 0
  rw [div_smul hj contDiff_const,
    div_smul (f := fun y => -dir i f y) hi.neg contDiff_const,
    fderiv_fun_neg]
  have hr := dir_comm hf i j x
  change fderiv ℝ (dir j f) x (axis i) = fderiv ℝ (dir i f) x (axis j) at hr
  simp [div,hr]

/-- Rotate the product of two derivatives in the i,j plane. -/
def wallRotation (η p : Point d → ℝ) (x : Point d) :=
  ∑ i, ∑ j, rotation i j (fun y => p y * (dir i η y * dir j p y)) x

theorem wallRotation_smooth (hη : ContDiff ℝ ∞ η) (hp : ContDiff ℝ ∞ p) :
    ContDiff ℝ ∞ (wallRotation η p) :=
  ContDiff.sum fun i _ => ContDiff.sum fun j _ =>
    rotation_smooth (hp.mul ((dir_smooth hη i).mul (dir_smooth hp j))) i j

theorem div_sum {ι : Type*} (s : Finset ι) {F : ι → Point d → Point d}
    (hF : ∀ i, ContDiff ℝ ∞ (F i)) (x : Point d) :
    div (fun y => ∑ i ∈ s, F i y) x = ∑ i ∈ s, div (F i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [div]
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    change div (F i + fun y => ∑ j ∈ s, F j y) x = _
    rw [div_add (hF i) (ContDiff.sum fun j _ => hF j),ih]

theorem wallRotation_div (hη : ContDiff ℝ ∞ η) (hp : ContDiff ℝ ∞ p) (x : Point d) :
    div (wallRotation η p) x = 0 := by
  let F := fun i j => rotation i j (fun y => p y * (dir i η y * dir j p y))
  have H i j : ContDiff ℝ ∞ (F i j) :=
    rotation_smooth (hp.mul ((dir_smooth hη i).mul (dir_smooth hp j))) i j
  unfold wallRotation
  rw [div_sum _ (fun i => ContDiff.sum fun j _ => H i j)]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [div_sum _ (H i)]
  exact Finset.sum_eq_zero fun j _ => rotation_div
    (hp.mul ((dir_smooth hη i).mul (dir_smooth hp j))) i j x

/-- Coefficient of the undifferentiated trace after integration by parts. -/
def wallRemainder (η p : Point d → ℝ) (x : Point d) :=
  ∑ i, ∑ j, rotation i j (fun y => dir i η y * dir j p y) x

theorem wallRemainder_smooth (hη : ContDiff ℝ ∞ η) (hp : ContDiff ℝ ∞ p) :
    ContDiff ℝ ∞ (wallRemainder η p) :=
  ContDiff.sum fun i _ => ContDiff.sum fun j _ =>
    rotation_smooth ((dir_smooth hη i).mul (dir_smooth hp j)) i j

theorem dir_mul (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (i : Fin d) (x : Point d) :
    dir i (fun y => f y * g y) x = f x * dir i g x + g x * dir i f x := by
  unfold dir
  rw [fderiv_fun_mul (hf.differentiable (by simp) x) (hg.differentiable (by simp) x)]
  simp

theorem dir_sum (f : Point d → ℝ) (x n : Point d) :
    (∑ i, dir i f x * ⟪n,axis i⟫) = ⟪n,gradient f x⟫ := by
  conv_rhs => rw [← Domain.sum_axis (gradient f x)]
  simp only [dir,← inner_gradient_left,inner_sum,real_inner_smul_right]
  exact Finset.sum_congr rfl fun i _ => by
    congr 1
    simp only [axis,EuclideanSpace.inner_single_right,one_mul]
    simp

theorem wallRotation_normal (hη : ContDiff ℝ ∞ η) (hp : ContDiff ℝ ∞ p)
    (x n : Point d) :
    ⟪n,wallRotation η p x⟫ =
      ⟪n,gradient η x⟫ * ‖gradient p x‖ ^ 2 -
      ⟪gradient p x,gradient η x⟫ * ⟪n,gradient p x⟫ + p x * ⟪n,wallRemainder η p x⟫ := by
  rw [← real_inner_self_eq_norm_sq,← dir_sum,← dir_sum p x (gradient p x),
    ← dir_sum η x (gradient p x),← dir_sum p x n]
  rw [Finset.sum_mul_sum,Finset.sum_mul_sum]
  simp only [wallRotation,wallRemainder,inner_sum,Finset.mul_sum,
    ← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [rotation,inner_add_right,real_inner_smul_right,
    dir_mul (g := fun y => dir i η y * dir j p y) hp ((dir_smooth hη i).mul (dir_smooth hp j))]
  simp only [dir,← inner_gradient_left]
  ring


end NavierStokes.Observability.Heat
