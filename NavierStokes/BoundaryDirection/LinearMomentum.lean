module

public import NavierStokes.BoundaryDirection.LinearTransport
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel

/-!
# Weak momentum of smooth wall extensions

The test vector may have nonzero divergence. The Laplacian is integrated by parts using only the zero trace of the test.
-/

@[expose] public section

open Set Filter MeasureTheory
open scoped ContDiff RealInnerProductSpace Topology

noncomputable section

namespace NavierStokes.BoundaryDirection

variable {d : ℕ}

open Domain Linear Linear.Boundary NormalWave Pressure Strong
open Remainder (bodyJet bodyJet_rep bodyJet_fst totalJet totalJet_fst)

variable {D : Domain d} {a b t R : ℝ}

variable [NeZero d] {W : Point d → Point d}

private theorem column_green {U : Point d → Point d} (hU : ContDiff ℝ ∞ U)
    {q r : D.Velocity} (hq : ⇑q =ᵐ[D.bulk] U)
    (j : Fin d) (hr : ⇑r =ᵐ[D.bulk] fun x => fderiv ℝ U x (axis j)) (z : D.H10Graph) :
    ⟪q,z.val.snd j⟫ + ⟪r,z.val.fst⟫ = 0 := by
  rw [D.velocity_inner_components,D.velocity_inner_components,← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro i _
  let e := EuclideanSpace.proj (𝕜 := ℝ) i
  apply D.column_parts i j (e.contDiff.comp hU) _ _ z
  · exact (D.componentBulk_ae i q).trans (hq.fun_comp e)
  · filter_upwards [D.componentBulk_ae i r,hr] with x hx hy
    rw [hx,hy,fderiv_comp x e.differentiableAt (hU.differentiable (by simp) x),e.fderiv]
    rfl

theorem body_lap_pair {w : D.Jet (Point d)} (hv : D.Represents w W)
    {q : D.Velocity} (hq : ⇑q =ᵐ[D.bulk] D.vectorLaplace W) (z : D.H10Graph) :
    ⟪q,z.val.fst⟫ = -⟪w.snd,z.val.snd⟫ := by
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
  exact eq_neg_of_add_eq_zero_right (column_green (hU j) (hv.2.2 j) j
    (hm j).coeFn_toLp z)

theorem body_momentum (D : Domain d) (B A : Background d) (t : ℝ) :
    MomentumAt D B t (bodyJet D A t).val (bodyRate D A t) 0 (-counterLoad D B A t) := by
  let v := Linear.Boundary.transport D B t (bodyJet D A t).val
  let q := counterLoad D B A t + v + bodyRate D A t
  have hq : ⇑q =ᵐ[D.bulk] D.vectorLaplace (A.slice t) := by
    filter_upwards [Lp.coeFn_add (counterLoad D B A t + v) (bodyRate D A t),
      Lp.coeFn_add (counterLoad D B A t) v,transport_ae D B A t,
      bodySlice_ae D (counter_smooth B A).continuous t,
      bodySlice_ae D (timePartial_smooth A.smooth).continuous t,
      ae_restrict_mem D.isOpen.measurableSet] with x hs ha hv hf he hx
    unfold q
    rw [hs,Pi.add_apply,ha,Pi.add_apply]
    unfold v counterLoad bodyRate
    rw [hv,hf,he,counter,Pi.sub_apply,Pi.sub_apply,Pi.add_apply,lapV_eq _ _ hx]
    abel
  intro z
  have hl := body_lap_pair (bodyJet_rep D A t) hq z
  change _ = ⟪-counterLoad D B A t - v - bodyRate D A t,z.val.fst⟫
  rw [show -counterLoad D B A t - v - bodyRate D A t = -q by unfold q; abel,
    inner_neg_left,hl,inner_zero_left,sub_zero,neg_neg]

omit [NeZero d] in
theorem momentum_add {B : Background d} {u v : D.Jet (Point d)} {r s f g : D.Velocity}
    {p q : D.Bulk ℝ} (hu : MomentumAt D B t u r p f)
    (hv : MomentumAt D B t v s q g) :
    MomentumAt D B t (u+v) (r+s) (p+q) (f+g) := by
  intro z
  have he : (u+v).snd = u.snd + v.snd := rfl
  rw [he,map_add]
  specialize hu z
  specialize hv z
  simp only [inner_sub_left,inner_add_left] at hu hv ⊢
  linarith only [hu,hv]

omit [NeZero d] in
theorem momentum_diff {B : Background d} {u v : D.Jet (Point d)} {r s f : D.Velocity}
    {p : D.Bulk ℝ} (hu : MomentumAt D B t (u+v) r p 0)
    (hv : MomentumAt D B t u s 0 (-f)) :
    MomentumAt D B t v (r-s) p f := by
  intro z
  have he : (u+v).snd = u.snd + v.snd := rfl
  specialize hu z
  specialize hv z
  rw [he,map_add] at hu
  simp only [inner_sub_left,inner_add_left,inner_neg_left,inner_zero_left] at hu hv ⊢
  linarith only [hu,hv]

end NavierStokes.BoundaryDirection
