module

public import NavierStokes.Spaces.TangentialPair
public import NavierStokes.Spaces.HDensity
public import NavierStokes.Spaces.LinearBoundary
import Mathlib.Tactic.Ring

/-!
# Solenoidal lifting of a tangential trace

The input to each antisymmetric pair is the product of a coordinate of
the trace with a coordinate of the normal. The sum removes the normal
projection, without any condition on the edge of the control patch.
-/

@[expose] public section

open Set Filter MeasureTheory
open scoped Topology RealInnerProductSpace

noncomputable section

namespace NavierStokes.Domain.TangentOperator

variable {d : ℕ} {D : Domain d}

theorem pair_sum (n u : Point d) (hn : ‖n‖ = 1) :
    (∑ i, ∑ j, ((n j * (n j * u i)) • axis i - (n i * (n j * u i)) • axis j)) =
      u - ⟪u,n⟫ • n := by
  have hd (x : Point d) : (∑ i, n i * x i) = ⟪x,n⟫ := by
    simp [PiLp.inner_apply]
  have hs (i : Fin d) :
      (∑ j, (n j * (n j * u i)) • axis i) = u i • axis i := by
    simp only [← mul_assoc,← Finset.sum_smul,← Finset.sum_mul,hd,real_inner_self_eq_norm_sq,
      hn,one_pow,one_mul]
  have ht (i : Fin d) :
      (∑ j, (n i * (n j * u i)) • axis j) = (n i * u i) • n := by
    conv_rhs => arg 2; rw [← sum_axis n]
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [smul_smul]; congr 1; ring
  simp only [Finset.sum_sub_distrib,hs,ht,← Finset.sum_smul,hd,sum_axis]

def Liftable (D : Domain d) (f : Point d → Point d) : Prop :=
  ∃ (v : D.Velocity) (b : D.Wall (Point d)), v ∈ D.H ∧ D.HasTrace v b ∧
    ⇑b =ᵐ[D.surface] f

theorem liftable_sum {ι : Type*} {f : ι → Point d → Point d} (s : Finset ι)
    (h : ∀ i, Liftable D (f i)) : Liftable D (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨0,0,D.zero_mem_V.1,D.h10_zero.zero_trace,Lp.coeFn_zero _ _ _⟩
  | @insert i s hi ih =>
    obtain ⟨u,a,hu,ha,he⟩ := h i
    obtain ⟨v,b,hv,hb,hf⟩ := ih
    simp only [Finset.sum_insert hi]
    exact ⟨u + v,a + b,(D.solenoidal univ).add_mem hu hv,ha.add hb,
      (Lp.coeFn_add _ _).trans (he.add hf)⟩

variable [NeZero d] (S : D.TangentOperator)
include S

theorem lift_tangent {u : D.Velocity} {a : D.Wall (Point d)} (ha : D.HasTrace u a) :
    ∃ v ∈ D.H, D.HasTrace v (a - D.normalWall (D.componentWall a)) := by
  let f := fun (i j : Fin d) (x : Point d) =>
    (D.normal x j * (D.normal x j * a x i)) • axis i -
      (D.normal x i * (D.normal x j * a x i)) • axis j
  have hl (i j : Fin d) : Liftable D (f i j) := by
    obtain ⟨A,hA⟩ := constant_multiplier D (EuclideanSpace.proj (𝕜 := ℝ) i)
    let c := A.act D.surface a
    obtain ⟨v,b,hv,hb,he⟩ := S.axis_pair ((normalFactor D j).hasTrace (A.hasTrace ha)) i j
    refine ⟨v,b,hv,hb,he.trans ?_⟩
    filter_upwards [normalFactor_ae j c,A.act_ae a,D.ae_boundary] with x hx hx' hy
    change c x = _ at hx'
    rw [hx,hx',hA _ (frontier_subset_closure hy)]
    rfl
  obtain ⟨v,b,hv,hb,he⟩ := liftable_sum Finset.univ
    (fun i => liftable_sum Finset.univ (hl i))
  have heq : b = a - D.normalWall (D.componentWall a) := by
    apply Lp.ext
    refine he.trans ?_
    filter_upwards [D.ae_boundary,Lp.coeFn_sub a (D.normalWall (D.componentWall a)),
      D.normalWall_ae (D.componentWall a),D.componentWall_ae a] with x hx hs hn hc
    rw [hs,Pi.sub_apply,hn,hc]
    exact pair_sum _ _ (D.normal_unit hx)
  exact ⟨v,hv,heq ▸ hb⟩

theorem subtract_tangent {Γ : Set (Point d)} {u : D.Velocity} (hu : u ∈ D.VGamma Γ) :
    ∃ v ∈ D.H, u - v ∈ D.VNormal Γ := by
  obtain ⟨hd,a,ha,ho⟩ := hu
  obtain ⟨v,hv,hb⟩ := S.lift_tangent ha
  refine ⟨v,hv,mem_VNormal_iff_scalar.mpr ⟨(D.solenoidal D.carrier).sub_mem hd
    (D.divFree_of_mem_H hv),D.componentWall a,?_,ho.componentWall⟩⟩
  simpa only [sub_sub_cancel] using ha.sub hb

theorem closure_VNormal_eq_L2Gamma (Γ : Set (Point d)) :
    closure (D.VNormal Γ) = D.L2Gamma Γ := by
  refine Subset.antisymm (closure_mono (D.VNormal_subset_VGamma Γ))
    (closure_minimal ?_ isClosed_closure)
  intro u hu
  obtain ⟨v,hv,hn⟩ := S.subtract_tangent hu
  have hv' : v ∈ closure (D.VNormal Γ) :=
    closure_mono (D.V_subset_VNormal Γ) (D.closure_V_eq_H.symm ▸ hv)
  have hm := (D.VNormalSpace Γ).topologicalClosure.add_mem
    (show u - v ∈ (D.VNormalSpace Γ).topologicalClosure from subset_closure hn) hv'
  rwa [sub_add_cancel] at hm

end NavierStokes.Domain.TangentOperator
