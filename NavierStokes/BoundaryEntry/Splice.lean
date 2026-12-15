module

public import NavierStokes.BoundaryEntry.Blend
public import NavierStokes.BoundaryEntry.Track
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # Two exact trajectories connected by a short smooth transition -/

@[expose] public section

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section

namespace NavierStokes.Linear.Boundary.Entry

open Domain

variable {d : ℕ} {D : Domain d} {a b s t K M r : ℝ} {u v : D.Path} {P Q Z : Pair d}

def weight (a s t : ℝ) : ℝ := 1 - ramp (a+(s-a)/3) ((s-a)/3) t

theorem weight_smooth (a s : ℝ) : ContDiff ℝ ∞ (weight a s) :=
  contDiff_const.sub (ramp_smooth _ _)

theorem weight_mem (a s t : ℝ) : weight a s t ∈ Icc (0:ℝ) 1 :=
  ⟨sub_nonneg.mpr (Real.smoothTransition.le_one _),
   sub_le_self _ (Real.smoothTransition.nonneg _)⟩

theorem weight_left (ha : a < s) (ht : t < a+(s-a)/3) :
    ∀ᶠ y in 𝓝 t, weight a s y = 1 := by
  filter_upwards [gt_mem_nhds ht] with y hy
  rw [weight,ramp_left (by linarith only [ha]) hy.le,sub_zero]

theorem weight_right (ha : a < s) (ht : a+2*(s-a)/3 < t) :
    ∀ᶠ y in 𝓝 t, weight a s y = 0 := by
  filter_upwards [lt_mem_nhds ht] with y hy
  rw [weight,ramp_right (by linarith only [ha]) (by linarith only [hy]),sub_self]

theorem weight_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ {a s : ℝ}, a < s → s-a ≤ 1 →
      ∀ t, ‖deriv (weight a s) t‖ ≤ C/(s-a) := by
  obtain ⟨C,hC,h⟩ := ramp_bound 1
  refine ⟨C*3,by linarith,?_⟩
  intro a s ha hs t
  have hr := h (σ := (s-a)/3) (by linarith) (by linarith) le_rfl (a+(s-a)/3) t 1 le_rfl
  rw [norm_iteratedFDeriv_one,← norm_deriv_eq_norm_fderiv,pow_one] at hr
  have hd := ((ramp_smooth (a+(s-a)/3) ((s-a)/3)).differentiable (by simp) t).hasDerivAt
  rw [show deriv (weight a s) t = _ from (hd.const_sub 1).deriv,norm_neg]
  exact hr.trans_eq (by rw [inv_div];ring)

def splice (P Q : Pair d) (a s : ℝ) := P.blend Q (weight_smooth a s)

theorem splice_left (P Q : Pair d) (ha : a < s) (ht : t < a+(s-a)/3) :
    (splice P Q a s).SameNear Q t :=
  (weight_left ha ht).mono fun _ h => P.blend_one Q _ h

theorem splice_right (P Q : Pair d) (ha : a < s) (ht : a+2*(s-a)/3 < t) :
    (splice P Q a s).SameNear P t :=
  (weight_right ha ht).mono fun _ h => P.blend_zero Q _ h

/-- The long trajectory P need only have been smoothed after the initial
quarter of the transition. The short trajectory Q determines the initial state. -/
structure Link (D : Domain d) (a s b : ℝ) (u v : D.Path) (P Q : Pair d) : Prop where
  short : a < s
  last : s ≤ b
  length : s-a ≤ 1
  after : ∀ t ∈ Icc (a+(s-a)/4) b, P.Models D u t
  before : ∀ t ∈ Icc a s, Q.Models D v t

namespace Link

variable (h : Link D a s b u v P Q)

include h

theorem solenoidal (ht : t ∈ Icc a b) :
    D.SmoothSolenoidal ((splice P Q a s).U t) := by
  refine ⟨((splice P Q a s).slice t).contDiffOn,fun x hx => ?_⟩
  rw [← trace_fderiv (((splice P Q a s).slice t).differentiable (by simp) x)]
  by_cases hl : t < a+(s-a)/3
  · rw [(splice_left P Q h.short hl).velocity]
    exact ((h.before _ ⟨ht.1,by linarith [h.short]⟩).1 x hx).1
  have hp := h.after t ⟨by linarith [h.short],ht.2⟩
  by_cases hr : s < t
  · rw [(splice_right P Q h.short (show a + 2 * (s-a)/3 < t by linarith [h.short])).velocity]
    exact (hp.1 x hx).1
  exact P.blend_div Q (weight_smooth a s) (hp.1 x hx).1
    ((h.before t ⟨ht.1,le_of_not_gt hr⟩).1 x hx).1

theorem velocity (ht : t ∈ Icc a s) :
    ⇑((1-weight a s t) • u t + weight a s t • v t) =ᵐ[D.bulk] (splice P Q a s).U t := by
  have hq := (h.before t ht).2
  by_cases hl : t < a+(s-a)/3
  · rw [(splice_left P Q h.short hl).velocity,(weight_left h.short hl).self_of_nhds,
      sub_self,zero_smul,one_smul,zero_add]
    exact hq
  have hp := (h.after t ⟨by linarith [h.short],ht.2.trans h.last⟩).2
  let c := weight a s t
  filter_upwards [hp,hq,Lp.coeFn_smul (1-c) (u t),Lp.coeFn_smul c (v t),
    Lp.coeFn_add ((1-c) • u t) (c • v t)] with x hx hy hu hv he
  change (((1-c) • u t + c • v t : D.Velocity) x) = c • (Q.U t x - P.U t x) + P.U t x
  rw [he,Pi.add_apply,hu,hv,Pi.smul_apply,Pi.smul_apply,hx,hy]
  module

theorem tail (ht : t ∈ Icc s b) : (splice P Q a s).Models D u t :=
  (splice_right P Q h.short (show a + 2 * (s-a)/3 < t by linarith [h.short,ht.1])).models
    (h.after _ ⟨by linarith [h.short,ht.1],ht.2⟩)

end Link

end NavierStokes.Linear.Boundary.Entry
