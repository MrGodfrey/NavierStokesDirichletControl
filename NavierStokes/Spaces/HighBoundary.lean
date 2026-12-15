module

public import NavierStokes.Spaces.Flatten
public import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft

/-!
# Extending differentiability to the closed fluid domain

Flatten the wall at the point under consideration. The fluid side then
contains a convex half-ball, and both changes of coordinates have
identity derivative at its centre.
-/

@[expose] public section

open Set Filter InnerProductSpace Metric
open scoped ContDiff RealInnerProductSpace Topology

namespace NavierStokes.Domain

variable {d : ℕ} {D : Domain d} {x : Point d}

theorem FlatChart.inverse_deriv (C : D.FlatChart x) :
    HasFDerivAt C.e.symm (ContinuousLinearMap.id ℝ _) (C.e x) := by
  apply C.e.hasFDerivAt_symm (f' := ContinuousLinearEquiv.refl ℝ _) (C.e.map_source C.center)
  rw [C.e.left_inv C.center]
  exact C.derivative

theorem FlatChart.interior_patch (C : D.FlatChart x) (hx : x ∈ closure D.carrier) :
    ∃ W : Set (Point d), IsOpen W ∧ Convex ℝ W ∧ C.e x ∈ closure W ∧
      closure W ⊆ C.e.target ∧ MapsTo C.e.symm W D.carrier ∧
      C.e ⁻¹' closure W ∈ 𝓝[closure D.carrier] x := by
  obtain ⟨r,hr,hsub⟩ := nhds_basis_closedBall.mem_iff.mp
    (C.e.open_target.mem_nhds (C.e.map_source C.center))
  let U := C.e.source ∩ C.e ⁻¹' ball (C.e x) r
  let W := ball (C.e x) r ∩ {z | ⟪D.normal x,z⟫ < 0}
  have ho : IsOpen U := C.e.isOpen_inter_preimage (s := ball (C.e x) r) isOpen_ball
  have hxU : x ∈ U := ⟨C.center,mem_ball_self (x := C.e x) hr⟩
  have hW : closure W ⊆ C.e.target := by
    apply Subset.trans _ hsub
    apply closure_minimal _ isClosed_closedBall
    exact fun z hz => ball_subset_closedBall hz.1
  have he : MapsTo C.e (U ∩ D.carrier) W :=
    fun y h => ⟨h.1.2,(C.inside y h.1.1).mp h.2⟩
  have hm : MapsTo C.e (U ∩ closure D.carrier) (closure W) := by
    intro y hy
    have hc : ContinuousWithinAt C.e (U ∩ D.carrier) y :=
      (C.e.continuousAt (x := y) hy.1.1).continuousWithinAt
    exact hc.mem_closure (ho.inter_closure hy) he
  have hc : Convex ℝ {z | ⟪D.normal x,z⟫ < 0} :=
    convex_halfSpace_lt (innerSL ℝ (D.normal x)).isLinear 0
  refine ⟨W,isOpen_ball.inter (isOpen_lt ((innerSL ℝ (D.normal x)).continuous)
    continuous_const),(convex_ball _ _).inter hc,hm ⟨hxU,hx⟩,hW,?_,?_⟩
  ·
    intro z hz
    have hzt := hW (subset_closure hz)
    rw [C.inside _ (C.e.map_target hzt),C.e.right_inv hzt]
    exact hz.2
  ·
    exact mem_of_superset (inter_mem (mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hxU))
      self_mem_nhdsWithin) hm

private theorem tangent_map {f : Point d → Point d} {s t : Set (Point d)}
    (hf : HasFDerivAt f (ContinuousLinearMap.id ℝ _) x) (hm : MapsTo f s t) :
    tangentConeAt ℝ s x ⊆ tangentConeAt ℝ t (f x) := by
  intro v hv
  obtain ⟨ι,l,hl,c,r,hr,hs,hc⟩ := exists_fun_of_mem_tangentConeAt hv
  have he : Tendsto (fun n => x + r n) l (𝓝 x) := by simpa using tendsto_const_nhds.add hr
  have ht := hf.continuousAt.tendsto.comp he
  refine mem_tangentConeAt_of_seq l c (fun n => f (x + r n) - f x)
    (by simpa using ht.sub (tendsto_const_nhds (x := f x))) ?_
    (hf.hasFDerivWithinAt.lim hr hs hc)
  filter_upwards [hs] with n hn
  rw [add_sub_cancel]
  exact hm hn

theorem uniqueDiffOn_closure (D : Domain d) : UniqueDiffOn ℝ (closure D.carrier) := by
  intro x hx
  by_cases hi : x ∈ D.carrier
  · exact (D.isOpen.uniqueDiffOn x hi).closure
  obtain ⟨C⟩ := flatChart_exists (D := D) (x := x) ⟨hx,by rwa [D.isOpen.interior_eq]⟩
  obtain ⟨W,ho,hc,hw,_,hm,_⟩ := C.interior_patch hx
  have ht := tangent_map C.inverse_deriv hm
  rw [C.e.left_inv C.center] at ht
  have hu := uniqueDiffWithinAt_convex hc (by simpa [ho.interior_eq] using (closure_nonempty_iff (s := W)).mp ⟨_,hw⟩) hw
  exact UniqueDiffWithinAt.closure ⟨hu.1.mono (Submodule.span_mono ht),hx⟩

end NavierStokes.Domain
