module

public import NavierStokes.Layers.CollarEstimate

/-! # Representation of the lift as a sum of weighted wall jets -/

@[expose] public section
noncomputable section

open Set Filter
open scoped RealInnerProductSpace ContDiff Topology

namespace NavierStokes.Domain.TubeWidth

variable {d : ℕ} {D : Domain d} (T : D.TubeWidth) {x y : Point d} {r : ℝ}

theorem to_core (hx : x ∈ T.tube) (h : |T.depth x| ≤ T.radius / 2) : x ∈ T.core :=
  ⟨(T.depth x,T.foot x),⟨abs_le.mp h,T.foot_mem hx⟩,T.tubePoint_coords hx⟩

def piolaWeight : T.Weight (Piola.End d) where
  val := T.tube.indicator fun z => deriv T.primitive (T.depth z) • T.piola (T.depth z) (T.foot z)
  smooth z hz := by
    have h := T.piola_smooth (T.wall_subset (T.foot_mem hz)) (r := T.depth z)
      (by rw [T.depth_wall (T.foot_mem hz),add_zero]; exact T.depth_lt hz)
    have hp := h.comp (f := fun w => (T.depth w,T.foot w)) z
      ((T.depth_smooth hz).prodMk (T.foot_smooth hz))
    apply ((T.primitive_deriv_smooth.contDiffAt.comp z (T.depth_smooth hz)).smul hp).congr_of_eventuallyEq
    exact (T.isOpen_tube.eventually_mem hz).mono fun _ hw => indicator_of_mem hw _
  zero z hz := by
    by_cases h : z ∈ T.tube
    · have he := T.primitive_vanish (lt_of_not_ge (fun h' => hz (T.to_core h h')))
      rw [indicator_of_mem h,he.deriv_eq,deriv_const',zero_smul ℝ (T.piola (T.depth z) (T.foot z))]
    exact indicator_of_notMem h _

def tangentWeight (i : Fin d) : T.Weight (Point d) where
  val z := T.piolaWeight.val z (axis i)
  smooth z hz := (T.piolaWeight.smooth z hz).clm_apply contDiffAt_const
  zero z hz := by rw [T.piolaWeight.zero z hz,zero_apply]

def normalWeight : T.Weight (Point d) where
  val := T.tube.indicator fun z => -T.primitive (T.depth z) •
    T.piola (T.depth z) (T.foot z) (T.inward (T.foot z))
  smooth z hz := by
    have h := T.piola_smooth (T.wall_subset (T.foot_mem hz)) (r := T.depth z)
      (by rw [T.depth_wall (T.foot_mem hz),add_zero]; exact T.depth_lt hz)
    have hp := h.comp (f := fun w => (T.depth w,T.foot w)) z
      ((T.depth_smooth hz).prodMk (T.foot_smooth hz))
    have hn := (T.inward_smooth (T.wall_subset (T.foot_mem hz))).comp z (T.foot_smooth hz)
    apply ((T.primitive_smooth.contDiffAt.comp z (T.depth_smooth hz)).neg.smul
      (hp.clm_apply hn)).congr_of_eventuallyEq
    exact (T.isOpen_tube.eventually_mem hz).mono fun _ hw => indicator_of_mem hw _
  zero z hz := by
    by_cases h : z ∈ T.tube
    · have he := T.primitive_vanish (lt_of_not_ge (fun h' => hz (T.to_core h h')))
      rw [indicator_of_mem h,he.self_of_nhds,neg_zero,zero_smul]
    exact indicator_of_notMem h _

def traceLift (b : Point d → Point d) (x : Point d) :=
  ∑ i, ((T.tangentWeight i).pull (fun z => b z i) +
    T.normalWeight.pull (D.wallDiff i (fun z => b z i))) x

theorem traceLift_eval (b : Point d → Point d) (x : Point d) :
    T.traceLift b x = T.piolaWeight.val x (b (T.foot x)) +
      (∑ i, D.wallDiff i (fun z => b z i) (T.foot x)) • T.normalWeight.val x := by
  simp only [traceLift,Pi.add_apply,Weight.pull,tangentWeight,Finset.sum_add_distrib,
    ← Finset.sum_smul,← map_smul,← map_sum,sum_axis]

theorem traceLift_eq {b : Point d → Point d} (hb : ContDiff ℝ ∞ b) :
    T.traceLift b = T.lift b := by
  funext z
  rw [T.traceLift_eval]
  by_cases hz : z ∈ T.tube
  · rw [← D.surfaceDiv_wallDiff (T.foot_closure hz) (hb.differentiable (by simp) _),
      lift,(T.extend_eq _ hz).self_of_nhds,layer,sample,zero_add,liftProfile,combine,
      tangential,correction,map_add,map_smul,map_smul,mul_smul]
    simp only [piolaWeight,normalWeight,indicator_of_mem hz,smul_apply]
    rw [smul_comm (D.surfaceDiv b (T.foot z))]
  have hn : z ∉ T.core := fun h => hz (T.core_subset h)
  rw [T.piolaWeight.zero z hn,T.normalWeight.zero z hn,
    lift,T.extend_zero (T.lift_capped _) hn,zero_apply,smul_zero,add_zero]

end NavierStokes.Domain.TubeWidth
