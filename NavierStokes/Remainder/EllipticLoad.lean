module

public import NavierStokes.Observability.HeatCalculus
public import NavierStokes.Remainder.SlowGraph
public import NavierStokes.Potential.MotionNS
public import NavierStokes.Stokes.NormalColumn
public import NavierStokes.Spaces.AreaFlux
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Identifying the full elliptic force of a smooth Dirichlet field -/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ContDiff RealInnerProductSpace
noncomputable section

namespace NavierStokes.Remainder

open Domain Strong Linear

variable {d : ℕ} {D : Domain d} {a b s t δ C H M : ℝ}
    {v : D.VGraph} {W : Point d → Point d} {hd : d = 2 ∨ d = 3}
    {N : D.VGraph →L[ℝ] D.Velocity →L[ℝ] D.Velocity}


variable [NeZero d]

private theorem gradient_killed {p : Point d → ℝ} (hp : ContDiff ℝ ∞ p)
    {q : D.Velocity} (hq : ⇑q =ᵐ[D.bulk] gradient p) (z : D.VGraph) :
    ⟪q,D.VEmbed z⟫ = 0 := by
  have h := HasTrace.green_divFree hp (D.VEmbed_mem z).2.zero_trace
    (D.divFree_of_mem_H (D.VEmbed_mem z).1)
  have hw : (∫ x, p x * ⟪D.normal x,(0:D.Wall (Point d)) x⟫ ∂D.surface) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [Lp.coeFn_zero (Point d) 2 D.surface] with x hx
    rw [hx,Pi.zero_apply,inner_zero_right,mul_zero]
    rfl
  have hh := (mul_eq_zero.mp (h.symm.trans hw)).resolve_left
    (NNReal.coe_ne_zero.mpr (Area.surfaceScale_pos d).ne')
  rw [L2.inner_def]
  refine (integral_congr_ae ?_).trans hh
  filter_upwards [hq] with x hx
  rw [hx]

private theorem derivative_killed {U : Point d → Point d} (hU : ContDiff ℝ ∞ U)
    {q r : D.Velocity} (hq : ⇑q =ᵐ[D.bulk] U)
    (j : Fin d) (hr : ⇑r =ᵐ[D.bulk] fun x => fderiv ℝ U x (axis j)) (z : D.VGraph) :
    ⟪q,z.val.snd j⟫ + ⟪r,D.VEmbed z⟫ = 0 := by
  rw [D.velocity_inner_components,D.velocity_inner_components,← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro i _
  let e := EuclideanSpace.proj (𝕜 := ℝ) i
  apply D.column_parts i j (e.contDiff.comp hU) _ _ (D.vToDirichlet z)
  · exact (D.componentBulk_ae i q).trans (hq.fun_comp e)
  · filter_upwards [D.componentBulk_ae i r,hr] with x hx hy
    rw [hx,hy,fderiv_comp x e.differentiableAt (hU.differentiable (by simp) x),e.fderiv]
    rfl

theorem jet_lap_pair {w : D.Jet (Point d)} (hv : D.Represents w W)
    {q : D.Velocity} (hq : ⇑q =ᵐ[D.bulk] D.vectorLaplace W) (z : D.VGraph) :
    ⟪q,D.VEmbed z⟫ = -⟪w.snd,z.val.snd⟫ := by
  let U := fun j x => fderiv ℝ W x (axis j)
  have hU (j) : ContDiff ℝ ∞ (U j) :=
    (hv.1.fderiv_right (by simp : ∞+1 ≤ ∞)).clm_apply contDiff_const
  have hm (j) := D.continuous_mem_bulk (((hU j).continuous_fderiv (by simp)).clm_apply
    (continuous_const (y := axis j)))
  let r := fun j => (hm j).toLp _
  have he : q = ∑ j, r j := by
    apply Lp.ext
    filter_upwards [hq,ae_restrict_mem D.isOpen.measurableSet,Lp.coeFn_finsetSum Finset.univ r,
      ae_all_iff.mpr fun j => (hm j).coeFn_toLp] with x hx hy hr hh
    rw [hx,hr,Finset.sum_apply,D.vectorLaplace_eq _ hy]
    exact Finset.sum_congr rfl fun j _ => (hh j).symm
  rw [he,sum_inner,PiLp.inner_apply,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j _
  exact eq_neg_of_add_eq_zero_right (derivative_killed (hU j) (hv.2.2 j) j
    (hm j).coeFn_toLp z)

theorem jet_elliptic_work {w : D.Jet (Point d)} (hv : D.Represents w W)
    {p : Point d → ℝ} (hp : ContDiff ℝ ∞ p)
    {q : D.Velocity} (hq : ⇑q =ᵐ[D.bulk] fun x => W x - D.vectorLaplace W x + gradient p x) (z : D.VGraph) :
    ⟪D.VEmbed z,q⟫ = ⟪D.VEmbed z,w.fst⟫ + ⟪z.val.snd,w.snd⟫ := by
  have hm := D.continuous_mem_bulk (Observability.Heat.grad_smooth hp).continuous
  let l := hm.toLp _
  let r := w.fst + l - q
  have he : ⇑r =ᵐ[D.bulk] D.vectorLaplace W := by
    filter_upwards [Lp.coeFn_sub (w.fst + l) q,Lp.coeFn_add (w.fst) l,
      hv.2.1,hm.coeFn_toLp,hq] with x hr hu hw hl hx
    change (w.fst + l - q) x = _
    unfold l at *
    rw [hr,Pi.sub_apply,hu,Pi.add_apply,hw,hl,hx]
    abel
  have hq' : q = w.fst + l - r := by unfold r; abel
  rw [real_inner_comm,hq',inner_sub_left,inner_add_left,gradient_killed hp hm.coeFn_toLp,
    jet_lap_pair hv he,add_zero,sub_neg_eq_add,real_inner_comm w.fst,real_inner_comm w.snd]

theorem elliptic_adjoint (hv : D.Represents v.val W)
    {p : Point d → ℝ} (hp : ContDiff ℝ ∞ p)
    {q : D.Velocity} (hq : ⇑q =ᵐ[D.bulk] fun x => W x - D.vectorLaplace W x + gradient p x) :
    D.VAdjoint q = v := by
  apply ext_inner_left ℝ
  intro z
  rw [VAdjoint,ContinuousLinearMap.adjoint_inner_right,jet_elliptic_work hv hp hq,
    D.VGraph_inner]
  rfl

end NavierStokes.Remainder
