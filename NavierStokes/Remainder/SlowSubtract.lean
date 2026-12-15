module

public import NavierStokes.Remainder.SlowSolution
public import NavierStokes.Remainder.SlowRegular
public import NavierStokes.Control.StrongShift
public import NavierStokes.Remainder.EllipticLoad
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Subtracting a stationary field from a free solution -/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
noncomputable section

namespace NavierStokes.Remainder

open Strong

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {i : V →L[ℝ] H} {a b : ℝ} {x y : V} {B : ℝ → V →L[ℝ] H}
    {N : V →L[ℝ] H →L[ℝ] H} {f d g q : ℝ → H} {w : ℝ → V}

theorem subtract_fixed (h : Solution i N a b y 0 w d g)
    (hm : MemLp q 2 (timeMeasure a b)) (hq : ∀ t ∈ Ioo a b, ContinuousLinearMap.adjoint i (q t) = x)
    (hf : ∀ t ∈ Ioo a b, q t = i x - f t - N x (q t))
    (hB : ∀ t ∈ Ioo a b, ∀ v z, ContinuousLinearMap.adjoint i z = v →
      B t v = i v - N x z - N v (q t)) :
    Evolution i N B a b (y-x) f (fun s => w s - x) d (g-q) := by
  refine ⟨by rw [h.initial],h.continuous.sub continuousOn_const,h.rate,h.elliptic.sub hm,
    fun t ht => ?_,?_,?_⟩
  · rw [map_sub,h.primitive t ht,map_sub]
    abel
  · filter_upwards [h.adjoint,ae_restrict_mem measurableSet_Ioo] with t ha ht
    rw [Pi.sub_apply,map_sub,ha,hq t ht]
  · filter_upwards [h.adjoint,h.equation,ae_restrict_mem measurableSet_Ioo] with t ha he ht
    have hv : ContinuousLinearMap.adjoint i ((g-q) t) = w t - x := by
      rw [Pi.sub_apply,map_sub,ha,hq t ht]
    rw [hB t ht _ _ hv,Pi.sub_apply,map_sub,map_sub,map_sub,map_sub,sub_apply,sub_apply]
    rw [Pi.zero_apply,zero_add] at he
    rw [← add_sub_assoc,he]
    conv_lhs => rhs; rw [hf t ht]
    abel

theorem next_evolution (hc : IsCompactOperator i) (hi : Function.Injective i)
    (hn : Relative i N) (hB : Continuous B) (hf : MemLp f 2 (timeMeasure b (b+1))) (x : V) :
    ∃ c ∈ Ioc b (b+1), ∃ w d g, Evolution i N B b c x f w d g := by
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hB.continuousOn : ContinuousOn B (Icc b (b+1)))
  let r := max ‖x‖ ‖hf.toLp _‖
  have hr : 0 ≤ r := (norm_nonneg x).trans (le_max_left ..)
  obtain ⟨T,hT,h⟩ := local_exists hc hi hn hr (abs_nonneg M)
  let c := min (b+1) (b+T/2)
  have hc : b < c := lt_min (lt_add_one _) (by linarith)
  have hc' : c ≤ b+1 := min_le_left ..
  have hlen : c-b < T := by linarith only [hT,show c ≤ b+T/2 from min_le_right ..]
  have hsub := timeMeasure_mono (le_refl b) hc'
  have hm := hf.mono_measure hsub
  have hh : ‖hm.toLp _‖ ≤ ‖hf.toLp _‖ := by
    rw [Lp.norm_toLp,Lp.norm_toLp]
    exact ENNReal.toReal_mono hf.eLpNorm_ne_top (eLpNorm_mono_measure _ hsub)
  exact ⟨c,⟨hc,hc'⟩,h hc.le hlen hB.continuousOn
    (fun t ht => (hM t (Icc_subset_Icc le_rfl hc' ht)).trans (le_abs_self _))
    x hm (le_max_left ..) (hh.trans (le_max_right ..))⟩

end NavierStokes.Remainder
