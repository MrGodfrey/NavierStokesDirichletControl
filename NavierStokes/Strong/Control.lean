module

public import NavierStokes.Strong.Quadratic
public import NavierStokes.Strong.Propagation
import Mathlib.Tactic.Linarith

/-! # Strong perturbations of a prescribed regular interval -/

@[expose] public section

open Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology NNReal
noncomputable section
namespace NavierStokes.Strong

variable {n : ℕ} {D : Domain n} {hd : n = 2 ∨ n = 3}
    {N : D.VGraph →L[ℝ] D.Velocity →L[ℝ] D.Velocity}
    {a b : ℝ} {x : D.VGraph} {f d g : ℝ → D.Velocity} {w : ℝ → D.VGraph}
    {F : NavierStokes.Force n}

variable {B C : ℝ → D.VGraph →L[ℝ] D.Velocity} {u : ℝ → D.VGraph} {e l : ℝ → D.Velocity}
    {r : ℝ} {A : LinearFlow (V := D.VGraph) (H := D.Velocity) D.VEmbed a b} {R : Response A N}


/-- A tail estimate independent of any time derivatives of the control. -/
def Propagates (w : ℝ → D.VGraph) (f : ℝ → D.Velocity) (a b : ℝ) : Prop :=
  ∀ {s t : ℝ}, a ≤ s → s ≤ t → t ≤ b → (∀ᵐ y ∂timeMeasure s t, f y = 0) →
    ‖w t‖ ≤ 4 * ‖w s‖

set_option maxHeartbeats 600000

theorem control (D : Domain n) (hd : n = 2 ∨ n = 3) (hr : 1 ≤ r) :
    ∃ T : ℝ, 0 < T ∧ ∀ {a b : ℝ}, a < b → b-a < T →
      ∀ {F : NavierStokes.Force n} (hf : Continuous F) {u : ℝ → D.VGraph}
        {B : ℝ → D.VGraph →L[ℝ] D.Velocity} {z : D.VGraph},
        D.Free (D.VEmbed ∘ u) a b → Linearizes hd B u a b →
        ‖u a‖ ≤ r → ‖u a+z‖ ≤ r → ‖body D hf a b‖ ≤ r →
        ∃ (v w : ℝ → D.VGraph) (d : ℝ → D.Velocity) (q : Force D.Velocity a b),
          D.LerayHopf (D.VEmbed (u a + z)) F (D.VEmbed ∘ v) a b ∧ EqOn v (u+w) (Icc a b) ∧
          Perturbation hd B a b z (Pressure.bodySlice D hf) w d q (max ‖z‖ ‖body D hf a b‖) ∧
          Propagates w (Pressure.bodySlice D hf) a b := by
  obtain ⟨N,_,hn,_,T,hT,ht⟩ := short_solver D hd (show 0 ≤ r by linarith)
  obtain ⟨U,hU,hu⟩ := free_propagation D hd (show 0 ≤ 4*r by linarith)
  refine ⟨min T U,lt_min hT hU,fun {a b} hab hlen {F} hf {u B z} hfree hB hx hz hb => ?_⟩
  obtain ⟨R,⟨S⟩⟩ := ht hab.le (lt_min_iff.mp hlen).1
  let p := (u a+z,body D hf a b)
  let o : Data D.VGraph D.Velocity a b := (u a,0)
  have hp : ‖p‖ ≤ r := max_le hz hb
  have ho : ‖o‖ ≤ r := max_le hx (norm_zero.trans_le ((norm_nonneg _).trans hx))
  have h := S.body_solution hf hz hb
  have k := S.free_solution hx
  have he := k.eq_free hn hfree rfl
  have heq : EqOn u (S.velocity o) (Icc a b) := fun t ht => D.VEmbed_injective (he ht)
  have hB' : Linearizes hd B (S.velocity o) a b := by
    filter_upwards [hB,ae_restrict_mem measurableSet_Ioo] with t bt hm
    rw [← heq (Ioo_subset_Icc_self hm)]
    exact bt
  have hpert := S.perturb hn hr hf hx hz hb hB'
  refine ⟨S.velocity p,S.velocity p - S.velocity o,_,_,h.leray hn hab,?_,hpert,?_⟩
  · intro t hm
    rw [Pi.add_apply,Pi.sub_apply,heq hm,add_sub_cancel]
  · intro s t ha hst htb hf'
    rcases hst.eq_or_lt with rfl|hst
    · linarith only [norm_nonneg ((S.velocity p - S.velocity o) s)]
    have hlen' : t - s < U := (sub_le_sub htb ha).trans_lt (lt_min_iff.mp hlen).2
    have bound (y : Data D.VGraph D.Velocity a b) (hy : ‖y‖ ≤ r) :
        ‖S.velocity y s‖ ≤ 4 * r :=
      (path_bound hab.le (S.state y) s).trans
        ((S.estimates hy).1.trans (mul_le_mul_of_nonneg_left hy (by norm_num)))
    exact hu hst.le hlen' (h.free_on hn ha hst htb hf')
      (k.free_on hn ha hst htb (ae_of_all _ fun _ => rfl))
      (bound p hp) (bound o ho) t (right_mem_Icc.mpr hst.le)

end NavierStokes.Strong
