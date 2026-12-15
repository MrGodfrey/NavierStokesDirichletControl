module

public import NavierStokes.Remainder.Evolution
public import NavierStokes.Strong.Stability
import Mathlib.Tactic.Linarith

/-!
# Fixed-point description of an arbitrary strong solution

The reference trajectory need not have been obtained from the contraction
solver on this particular interval. Its Stokes load determines an exact
fixed point, with a norm controlled by its rate and elliptic load.
-/

@[expose] public section

open Set MeasureTheory Filter
open scoped ContDiff RealInnerProductSpace Topology

noncomputable section

namespace NavierStokes.Strong

open Stokes Remainder

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {i : V →L[ℝ] H} {a b s t r ε : ℝ} {x y : V}
    {N : V →L[ℝ] H →L[ℝ] H} {w : ℝ → V} {d g f : ℝ → H}

variable {A : LinearFlow i a b}

theorem Solution.as_fixed (hw : Solution i N a b x f w d g)
    (hc : IsCompactOperator i) (hi : Function.Injective i) (hab : a ≤ b)
    (hf : MemLp f 2 (timeMeasure a b)) (R : Response A N) :
    let z : Data V H a b := (x,(hw.rate.add hw.elliptic).toLp (d+g))
    EqOn w (A.velocity z) (Icc a b) ∧
      z = (x,hf.toLp f) + R.L z + R.B z z := by
  let h := hw.rate.add hw.elliptic
  let z : Data V H a b := (x,h.toLp (d+g))
  have hp := change_representatives hab (Evolution.of_solution hw).stokes
    (fun _ _ => rfl) h.coeFn_toLp.symm hw.rate.coeFn_toLp.symm
  obtain ⟨he,hr⟩ := MaximalBound.unique (maximalBound hc hi hab) hab (z := z) hp (A.solution z)
  have hg : ⇑(A.elliptic z) =ᵐ[timeMeasure a b] g := by
    filter_upwards [Lp.coeFn_sub z.2 (A.rate z),h.coeFn_toLp,hw.rate.coeFn_toLp] with t ht ht' hj
    change (z.2 - A.rate z : Force H a b) t = _
    rw [ht,Pi.sub_apply,← hr,hj,show z.2 t = _ from ht',Pi.add_apply,add_sub_cancel_left]
  refine ⟨he,Prod.ext (by change x = x + 0 + 0; simp) ?_⟩
  change z.2 = hf.toLp f + R.mass z + -(R.conv z z)
  rw [← sub_eq_add_neg]
  apply Lp.ext
  filter_upwards [h.coeFn_toLp,Lp.coeFn_sub (hf.toLp f + R.mass z) (R.conv z z),
    Lp.coeFn_add (hf.toLp f) (R.mass z),hf.coeFn_toLp,R.mass_eq z,R.conv_eq z z,hg,
    hw.equation,ae_restrict_mem measurableSet_Ioo] with t ht hs hu hf' hm hv hg' heq hmem
  rw [show z.2 t = _ from ht,hs,Pi.sub_apply,hu,Pi.add_apply,Pi.add_apply,hf',hm,hv,hg',
    ← show w t = A.velocity z t from he (Ioo_subset_Icc_self hmem)]
  exact heq

theorem Solution.stable_step (hw : Solution i N a b x f w d g)
    (hc : IsCompactOperator i) (hi : Function.Injective i) (hab : a ≤ b)
    (hf : MemLp f 2 (timeMeasure a b)) (R : Response A N)
    (hs : ‖R.L‖ + 4 * bnorm R.B * r ≤ 1/2)
    (hx : ‖x‖ ≤ r) (hg : ‖(hw.rate.add hw.elliptic).toLp (d+g)‖ ≤ r)
    (hf' : ‖hf.toLp f‖ ≤ r) (hy : ‖y‖ ≤ r) :
    ∃ u v p, Solution i N a b y f u v p ∧
      ∀ t ∈ Icc a b, ‖u t - w t‖ ≤ 4*‖y-x‖ := by
  let z : Data V H a b := (x,(hw.rate.add hw.elliptic).toLp (d+g))
  let z₀ : Data V H a b := (x,hf.toLp f)
  let p : Data V H a b := (y,hf.toLp f)
  have hz : ‖z‖ ≤ r := max_le hx hg
  have hp : ‖p‖ ≤ r := max_le hy hf'
  obtain ⟨he,h⟩ := hw.as_fixed hc hi hab hf R
  obtain ⟨v,hv,_,_,hstable⟩ := Energy.small_linear_quadratic R.L R.B
    (K := bnorm R.B) le_rfl hp hs
  have hu := R.solution hv
  have hdist := hstable z₀ z (by linarith only [hz,norm_nonneg z]) h
  have hp' : ‖p-z₀‖ = ‖y-x‖ := by simp [p,z₀,Prod.norm_def]
  rw [hp'] at hdist
  refine ⟨A.velocity v,A.rate v,A.elliptic v,?_,?_⟩
  · refine ⟨hu.initial,hu.continuous,hu.rate,hu.elliptic,hu.primitive,hu.adjoint,?_⟩
    filter_upwards [hu.equation,hf.coeFn_toLp] with t ht hft
    rw [← hft]
    exact ht
  · intro t ht
    rw [he ht]
    have hvel : A.velocity v t - A.velocity z t = A.velocity (v-z) t := by
      rw [sub_eq_add_neg v,← neg_one_smul ℝ z,A.add,A.smul,neg_one_smul,sub_eq_add_neg]
    rw [hvel]
    exact (A.velocity_le _ _).trans (by linarith only [hdist])

end NavierStokes.Strong
