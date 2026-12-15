module

public import NavierStokes.Strong.Local
import Mathlib.Tactic.Linarith

/-! # Short time stability in the three maximal regularity norms -/

@[expose] public section

open Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology NNReal
noncomputable section
namespace NavierStokes.Strong


variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {i : V →L[ℝ] H} {a b : ℝ}


variable {N : V →L[ℝ] H →L[ℝ] H} {A : LinearFlow i a b} {R : Response A N} {r : ℝ}

namespace Solver

variable (S : Solver R r)

def state (x : Data V H a b) := A.state (S.value x)
def rate (x : Data V H a b) := A.rate (S.value x)
def elliptic (x : Data V H a b) := A.elliptic (S.value x)
def velocity (x : Data V H a b) := A.velocity (S.value x)

theorem solution {x : Data V H a b} (hx : ‖x‖ ≤ r) :
    Solution i N a b x.1 x.2 (S.velocity x) (S.rate x) (S.elliptic x) :=
  R.solution (S.fixed x hx)

omit [CompleteSpace V] [CompleteSpace H] in
theorem stability {x y : Data V H a b} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) :
    ‖S.state x - S.state y‖ ≤ 4 * ‖x-y‖ ∧
    ‖S.rate x - S.rate y‖ ≤ 4 * ‖x-y‖ ∧
    ‖S.elliptic x - S.elliptic y‖ ≤ 6 * ‖x-y‖ := by
  have hs := S.stable x y hx hy
  unfold state rate elliptic
  rw [← map_sub,← map_sub,← map_sub]
  let z := S.value x - S.value y
  refine ⟨?_,?_,?_⟩
  · linarith only [hs,(A.state.le_opNorm z).trans
      (mul_le_mul_of_nonneg_right A.state_le (norm_nonneg _))]
  · linarith only [hs,(A.rate.le_opNorm z).trans
      (mul_le_mul_of_nonneg_right A.rate_le (norm_nonneg _))]
  · linarith only [hs,A.elliptic_le z]

omit [CompleteSpace V] [CompleteSpace H] in
theorem velocity_stability {x y : Data V H a b} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) (t : ℝ) :
    ‖S.velocity x t - S.velocity y t‖ ≤ 4 * ‖x-y‖ :=
  (path_bound A.ordered (S.state x - S.state y) t).trans (S.stability hx hy).1

omit [CompleteSpace V] [CompleteSpace H] in
theorem estimates {x : Data V H a b} (hx : ‖x‖ ≤ r) :
    ‖S.state x‖ ≤ 4 * ‖x‖ ∧ ‖S.rate x‖ ≤ 4 * ‖x‖ ∧ ‖S.elliptic x‖ ≤ 6 * ‖x‖ := by
  have h0 : ‖(0 : Data V H a b)‖ ≤ r := (norm_zero.trans_le ((norm_nonneg _).trans hx))
  have he : S.value 0 = 0 := norm_eq_zero.mp (le_antisymm
    (by simpa using S.bound _ h0) (norm_nonneg _))
  simpa only [state,rate,elliptic,he,map_zero,sub_zero] using S.stability hx h0

end Solver

theorem Relative.exists_solution (h : Relative i N) (hc : IsCompactOperator i)
    (hi : Function.Injective i) (hr : 0 ≤ r) :
    ∃ T : ℝ, 0 < T ∧ ∀ {a b : ℝ}, a ≤ b → b-a < T →
      ∀ (x : V) {f : ℝ → H} (hf : MemLp f 2 (timeMeasure a b)),
        ‖x‖ ≤ r → ‖hf.toLp _‖ ≤ r →
        ∃ w d g, Solution i N a b x f w d g ∧
          ∀ t ∈ Icc a b, ‖w t‖ ≤ 4 * max ‖x‖ ‖hf.toLp _‖ := by
  obtain ⟨T,hT,ht⟩ := h.local_solver hc hi hr
  refine ⟨T,hT,fun {a b} hab hlen x {f} hf hx hforce => ?_⟩
  obtain ⟨R,⟨S⟩⟩ := ht hab hlen
  let z : Data V H a b := (x,hf.toLp f)
  have hz : ‖z‖ ≤ r := max_le hx hforce
  have hs := S.solution hz
  refine ⟨S.velocity z,S.rate z,S.elliptic z,⟨hs.initial,hs.continuous,hs.rate,hs.elliptic,
    hs.primitive,hs.adjoint,?_⟩,fun t _ => ?_⟩
  · filter_upwards [hs.equation,hf.coeFn_toLp] with t he ht
    rw [← ht]
    exact he
  · exact (path_bound hab (S.state z) t).trans (S.estimates hz).1

end NavierStokes.Strong
