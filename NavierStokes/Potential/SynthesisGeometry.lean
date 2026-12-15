module

public import NavierStokes.Potential.SynthesisSlip
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Tangential contractions of the wall projection and its derivative -/

@[expose] public section

open Set Filter Topology
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace NavierStokes.Domain

variable {d : ℕ} {D : Domain d} {x : Point d}

def wallN (D : Domain d) (i : Fin d) : Point d → ℝ := fun x => D.normalExtension x i

def wallP (D : Domain d) (i l : Fin d) : Point d → ℝ := fun x => D.wallAxis i x l

theorem wallN_smooth (D : Domain d) (i : Fin d) : ContDiff ℝ ∞ (D.wallN i) :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp D.normalExtension_smooth

theorem wallP_smooth (D : Domain d) (i l : Fin d) : ContDiff ℝ ∞ (D.wallP i l) :=
  (EuclideanSpace.proj (𝕜 := ℝ) l).contDiff.comp (D.wallAxis_smooth i)

theorem wallP_eq (D : Domain d) (i l : Fin d) (x : Point d) :
    D.wallP i l x = (if l = i then 1 else 0) - D.wallN i x * D.wallN l x := by
  simp [wallP,wallN,wallAxis,axis,PiLp.single_apply]

theorem wallP_symm (D : Domain d) (i l : Fin d) (x : Point d) :
    D.wallP i l x = D.wallP l i x := by
  by_cases he : i = l
  · rw [he]
  · simp [wallP_eq,he,Ne.symm he,mul_comm]

theorem wallN_unit (hx : x ∈ frontier D.carrier) :
    ∑ i, D.wallN i x * D.wallN i x = 1 := by
  simp_rw [wallN,D.normalExtension_eq hx,← sq]
  rw [← EuclideanSpace.real_norm_sq_eq,D.normal_unit hx,one_pow]

theorem wallP_apply (D : Domain d) (i : Fin d) (x : Point d) (v : Fin d → ℝ) :
    ∑ l, D.wallP i l x * v l = v i - D.wallN i x * ∑ l, D.wallN l x * v l := by
  simp only [wallP_eq,sub_mul,Finset.sum_sub_distrib,Finset.mul_sum,mul_assoc,ite_mul,
    one_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true]

theorem wallP_normal (hx : x ∈ frontier D.carrier) (i : Fin d) :
    ∑ l, D.wallP i l x * D.wallN l x = 0 := by
  rw [wallP_apply,wallN_unit hx,mul_one,sub_self]

theorem wallP_square (hx : x ∈ frontier D.carrier) (i j : Fin d) :
    ∑ l, D.wallP i l x * D.wallP j l x = D.wallP i j x := by
  rw [wallP_apply,← wallP_symm D i j x]
  have h : ∑ l, D.wallN l x * D.wallP j l x = 0 := by
    simp_rw [mul_comm (D.wallN _ x)]
    exact wallP_normal hx j
  rw [h,mul_zero,sub_zero]

theorem wallP_trace (hx : x ∈ frontier D.carrier) :
    ∑ i, D.wallP i i x = (d : ℝ) - 1 := by
  simp only [wallP_eq,↓reduceIte,Finset.sum_sub_distrib,wallN_unit hx]
  simp

theorem wallN_dot_diff (hx : x ∈ frontier D.carrier) (u : Point d → ℝ) :
    ∑ i, D.wallN i x * D.wallDiff i u x = 0 := by
  have h : ∑ i, D.wallN i x • D.wallAxis i x = 0 := by
    apply PiLp.ext
    intro l
    change EuclideanSpace.proj l (∑ i, D.wallN i x • D.wallAxis i x) = 0
    rw [map_sum]
    simp_rw [map_smul]
    change ∑ i, D.wallN i x * D.wallP i l x = 0
    simp_rw [wallP_symm D _ l, mul_comm (D.wallN _ x)]
    exact wallP_normal hx l
  have he := congrArg (fderivWithin ℝ u (closure D.carrier) x) h
  rw [map_sum,map_zero] at he
  simp_rw [map_smul] at he
  exact he

theorem wallP_diff (hx : x ∈ frontier D.carrier) (u : Point d → ℝ) (i : Fin d) :
    ∑ j, D.wallP i j x * D.wallDiff j u x = D.wallDiff i u x := by
  rw [wallP_apply,wallN_dot_diff hx,mul_zero,sub_zero]

theorem wallN_diff_normal (hx : x ∈ frontier D.carrier) (j : Fin d) :
    ∑ l, D.wallN l x * D.wallDiff j (D.wallN l) x = 0 := by
  let A := fun i => D.wallN i * D.wallN i
  have hA (i) : ContDiff ℝ ∞ (A i) := (D.wallN_smooth i).mul (D.wallN_smooth i)
  let f := fun y => ∑ i, A i y
  have hf : ContDiff ℝ ∞ f := ContDiff.sum (f := A) (fun i _ => hA i)
  have he : EqOn f (fun _ => 1) (frontier D.carrier) :=
    fun _ hy => wallN_unit hy
  have e := wallDiff_congr (D := D) hf.contDiffOn contDiffOn_const he j hx
  have hx' := frontier_subset_closure hx
  rw [wallDiff,wallDiff,fderivWithin_const_apply] at e
  unfold f at e
  rw [fderivWithin_fun_sum (A := A) (D.uniqueDiffOn_closure _ hx')
    (fun i _ => ((hA i).differentiable (by simp) x).differentiableWithinAt),sum_apply] at e
  change ∑ i, D.wallDiff j (D.wallN i * D.wallN i) x = 0 at e
  simp_rw [fun i => wallDiff_mul (D.wallN_smooth i).contDiffOn
    (D.wallN_smooth i).contDiffOn hx' j,Finset.sum_add_distrib] at e
  exact add_self_eq_zero.mp e

theorem wallP_deriv (hx : x ∈ frontier D.carrier) (i j l : Fin d) :
    D.wallDiff j (D.wallP i l) x =
      -(D.wallN i x * D.wallDiff j (D.wallN l) x +
        D.wallN l x * D.wallDiff j (D.wallN i) x) := by
  have he : D.wallP i l = (fun _ => if l = i then 1 else 0) - D.wallN i * D.wallN l :=
    funext (D.wallP_eq i l)
  have hx' := frontier_subset_closure hx
  rw [he,wallDiff,fderivWithin_sub (g := D.wallN i * D.wallN l) (D.uniqueDiffOn_closure _ hx')
    (differentiableWithinAt_const _) (((D.wallN_smooth i).mul
      (D.wallN_smooth l)).differentiable (by simp) x).differentiableWithinAt,
    fderivWithin_const_apply,zero_sub,neg_apply]
  exact congrArg Neg.neg (wallDiff_mul (D.wallN_smooth i).contDiffOn
    (D.wallN_smooth l).contDiffOn hx' j)

theorem wallP_dot_deriv (hx : x ∈ frontier D.carrier) (k i j : Fin d) :
    ∑ l, D.wallP k l x * D.wallDiff j (D.wallP i l) x =
      -(D.wallN i x * D.wallDiff j (D.wallN k) x) := by
  have h : ∑ l, D.wallP k l x * D.wallDiff j (D.wallN l) x =
      D.wallDiff j (D.wallN k) x := by
    rw [wallP_apply,wallN_diff_normal hx,mul_zero,sub_zero]
  simp_rw [wallP_deriv hx,mul_neg,mul_add,mul_left_comm (D.wallP k _ x) (D.wallN i x),
    ← mul_assoc (D.wallP k _ x) (D.wallN _ x),Finset.sum_neg_distrib,Finset.sum_add_distrib,
    ← Finset.mul_sum,← Finset.sum_mul,h,wallP_normal hx,zero_mul,add_zero]

end NavierStokes.Domain
