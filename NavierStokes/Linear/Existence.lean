module

public import NavierStokes.Linear.Operator
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Global linearized evolution in the strong class

No smallness condition is imposed on the interval or drift. The
estimates are uniform over restrictions of a fixed compact interval.
-/

@[expose] public section

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology

noncomputable section

namespace NavierStokes.Linear

open Strong Stokes

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace V] [CompleteSpace H]
    {i : V →L[ℝ] H} {a b M : ℝ} {x : V} {f d : ℝ → H} {w : ℝ → V}
    {B : ℝ → V →L[ℝ] H}
    (hc : IsCompactOperator i) (hi : Function.Injective i)
    (hB : ContinuousOn B (Icc a b)) (hf : MemLp f 2 (timeMeasure a b))

include hc hi hB hf in
theorem solve (hab : a ≤ b) (x : V) :
    ∃ w d, Solution i B a b x f w d := by
  let A := linearFlow hc hi hab
  obtain ⟨K,hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hB
  have hk := (norm_nonneg (B a)).trans (hK a (left_mem_Icc.mpr hab))
  obtain ⟨W,hW,_⟩ := (output_volterra A hB hf x hc hi hK).existsUnique hk
  have h := output_spec A hB hf x W
  rw [hW] at h
  exact ⟨_,_,h⟩

namespace Solution

omit [CompleteSpace V] [CompleteSpace H] in
theorem strong (h : Solution i B a b x f w d) :
    StrongSolution i a b x (rhs B f w) w d := h

omit [CompleteSpace V] [CompleteSpace H] in
def pathOf (h : Solution i B a b x f w d) : C(Icc a b,V) :=
  ⟨fun t => w t,h.strong.continuous.domRestrict⟩

include hc hi hB hf in
theorem fixed (h : Solution i B a b x f w d) (A : LinearFlow i a b) :
    output A hB hf x h.pathOf = h.pathOf := by
  have hg : rhs B f (path A.ordered h.pathOf) =ᵐ[timeMeasure a b] rhs B f w := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [rhs,rhs,path_apply _ _ (Ioo_subset_Icc_self ht)]
    rfl
  have hs := change_representatives A.ordered (output_spec A hB hf x h.pathOf)
    (u := path A.ordered (output A hB hf x h.pathOf)) (fun _ _ => rfl) hg
    (EventuallyEq.refl _ _)
  have hu := (hs.unique hc hi h.strong A.ordered).1
  ext t
  have he := hu t.property
  rwa [path_apply _ _ t.property] at he

include hc hi hB hf in
theorem form_bound (h : Solution i B a b x f w d)
    (hb : ∀ t ∈ Icc a b, ‖B t‖ ≤ M) {t : ℝ} (ht : t ∈ Icc a b) :
    ‖w t‖ ≤ 4 * weight a M b * max ‖x‖ ‖hf.toLp _‖ := by
  let A := linearFlow hc hi (ht.1.trans ht.2)
  have hm := (norm_nonneg _).trans (hb t ht)
  have hF := (output_volterra A hB hf x hc hi hb).bound hm (h.fixed hc hi hB hf A)
  refine (h.pathOf.norm_coe_le_norm ⟨t,ht⟩).trans (hF.trans ?_)
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (output_zero A hB hf x) (by norm_num : (0:ℝ) ≤ 2))
    (weight_pos a M b).le).trans_eq ?_
  ring

include hc hi hB hf in
theorem unique {u : ℝ → V} {e : ℝ → H} (h : Solution i B a b x f w d)
    (k : Solution i B a b x f u e) (hab : a ≤ b) :
    EqOn w u (Icc a b) ∧ d =ᵐ[timeMeasure a b] e := by
  let A := linearFlow hc hi hab
  obtain ⟨K,hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hB
  have hk := (norm_nonneg (B a)).trans (hK a (left_mem_Icc.mpr hab))
  have hF := (output_volterra A hB hf x hc hi hK).existsUnique hk
  have he := hF.unique (h.fixed hc hi hB hf A) (k.fixed hc hi hB hf A)
  have hw : EqOn w u (Icc a b) := fun t ht => DFunLike.congr_fun he ⟨t,ht⟩
  have hg : rhs B f w =ᵐ[timeMeasure a b] rhs B f u := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [rhs,rhs,hw (Ioo_subset_Icc_self ht)]
  exact (change_representatives hab h.strong (u := w) (fun _ _ => rfl) hg
    (EventuallyEq.refl _ _)).unique hc hi k.strong hab

end Solution

end NavierStokes.Linear
