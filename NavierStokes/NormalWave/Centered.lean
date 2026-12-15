module

public import NavierStokes.NormalWave.NeumannTime
public import NavierStokes.Layers.CollarNeumann
import Mathlib.Tactic.Ring

/-!
# The centered scalar equation and its actual wall trace

A smooth representative of the Neumann lift has exactly zero normal
derivative, including on the wall itself.
-/

@[expose] public section

open Set Filter
open scoped ContDiff RealInnerProductSpace Topology

noncomputable section

namespace NavierStokes.NormalWave

variable {d : ℕ}

open Linear Domain Strong MeasureTheory TopologicalSpace

variable {D : Domain d} {f : SpaceTime d → ℝ} {x : Point d} {t : ℝ}
    {u v : Point d → ℝ}

def scalarLap (u : Point d → ℝ) (x : Point d) := Piola.div (gradient u) x

theorem grad_smooth (hu : ContDiff ℝ ∞ u) : ContDiff ℝ ∞ (gradient u) :=
  (InnerProductSpace.toDual ℝ (Point d)).symm.contDiff.comp (hu.fderiv_right (by simp))

theorem scalarLap_smooth (hu : ContDiff ℝ ∞ u) : ContDiff ℝ ∞ (scalarLap u) := by
  have h : scalarLap u =
      fun x => ∑ i, fderiv ℝ (fun z => gradient u z i) x (axis i) :=
    funext fun _ => Piola.div_coords ((grad_smooth hu).differentiable (by simp) _)
  rw [h]
  exact ContDiff.sum fun i _ =>
    ((contDiff_euclidean.mp (grad_smooth hu) i).fderiv_right (by simp)).clm_apply contDiff_const

theorem grad_add (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) :
    gradient (fun y => u y + v y) = fun y => gradient u y + gradient v y := by
  funext y
  rw [gradient,fderiv_fun_add (hu.differentiable (by simp) y) (hv.differentiable (by simp) y),
    map_add]
  rfl

theorem grad_scale (hu : ContDiff ℝ ∞ u) (c : ℝ) :
    gradient (fun y => c * u y) = fun y => c • gradient u y := by
  funext y
  rw [gradient,fderiv_const_mul (hu.differentiable (by simp) y),map_smul]
  rfl

theorem scalarLap_add (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) (x : Point d) :
    scalarLap (fun y => u y + v y) x = scalarLap u x + scalarLap v x := by
  unfold scalarLap Piola.div
  rw [grad_add hu hv,fderiv_fun_add ((grad_smooth hu).differentiable (by simp) x)
      ((grad_smooth hv).differentiable (by simp) x),map_add]

theorem scalarLap_scale (hu : ContDiff ℝ ∞ u) (c : ℝ) (x : Point d) :
    scalarLap (fun y => c * u y) x = c * scalarLap u x := by
  unfold scalarLap Piola.div
  rw [grad_scale hu,fderiv_fun_const_smul ((grad_smooth hu).differentiable (by simp) x),
    map_smul,smul_eq_mul]

def mass (D : Domain d) (h : ContDiff ℝ ∞ f) (t : ℝ) := D.scalarMass (bulk D h t)

theorem mass_eq (D : Domain d) (h : ContDiff ℝ ∞ f) (t : ℝ) :
    mass D h t = ∫ x, f (t,x) ∂D.bulk := by
  rw [mass,D.scalarMass_eq]
  exact integral_congr_ae (bulk_ae D h t)

variable [NeZero d]

theorem solution_grad (h : ContDiff ℝ ∞ f) (hu : ContDiff ℝ ∞ u)
    (he : EqOn (fun y => solution D h (t,y)) u (closure D.carrier)) (hx : x ∈ closure D.carrier) :
    gradient u x = D.neumannGradient (bulk D h t) x := by
  unfold gradient neumannGradient gradientWithin
  rw [← (hu.differentiable (by simp) x).fderivWithin (D.uniqueDiffOn_closure _ hx),
    ← fderivWithin_congr' he hx]
  rfl

theorem solution_wall (h : ContDiff ℝ ∞ f) (hu : ContDiff ℝ ∞ u)
    (he : EqOn (fun y => solution D h (t,y)) u (closure D.carrier)) (hx : x ∈ frontier D.carrier) :
    ⟪D.normal x,gradient u x⟫ = 0 := by
  rw [solution_grad h hu he (frontier_subset_closure hx)]
  exact D.neumannGradient_wall (D.neumann_all
    (h.comp (contDiff_const.prodMk contDiff_id)) (bulk_ae D h t)) hx

theorem solution_centered (h : ContDiff ℝ ∞ f) (hu : ContDiff ℝ ∞ u)
    (he : EqOn (fun y => solution D h (t,y)) u (closure D.carrier)) (hx : x ∈ D.carrier) :
    scalarLap u x = f (t,x) - mass D h t / volume.real D.carrier := by
  have heq : gradient u =ᶠ[𝓝 x] D.neumannGradient (bulk D h t) :=
    (D.isOpen.eventually_mem hx).mono fun _ hy => solution_grad h hu he (subset_closure hy)
  have hs := D.neumann_all (h.comp (contDiff_const.prodMk contDiff_id)) (bulk_ae D h t)
  have hc : ⇑(D.centered (bulk D h t)) =ᵐ[D.bulk]
      fun y => f (t,y) - mass D h t / volume.real D.carrier := by
    filter_upwards [D.centered_ae (bulk D h t),bulk_ae D h t] with y hy hy'
    rw [hy,hy',mass,D.scalarMass_eq]
  rw [scalarLap,Piola.div,heq.fderiv_eq,← Piola.div,
    Piola.div_coords (closure_diff_at (D.neumannGradient_smooth hs) hx)]
  exact D.neumannGradient_div hs
    ((h.continuous.comp (continuous_const.prodMk continuous_id)).sub continuous_const).continuousOn hc hx

theorem solution_zero (D : Domain d) (h : ContDiff ℝ ∞ f) (hz : ∀ y, f (t,y) = 0)
    (hx : x ∈ closure D.carrier) : solution D h (t,x) = 0 := by
  have he : bulk D h t = 0 := by
    refine Lp.ext ((bulk_ae D h t).trans ?_)
    filter_upwards [Lp.coeFn_zero ℝ 2 D.bulk] with y hy
    rw [hz,hy,Pi.zero_apply]
  have h₀ := highRep_eq (D := D) isOpen_univ (continuousOn_const (c := (0:ℝ)))
    ((Lp.coeFn_zero ℝ 2 D.bulk).symm.mono fun _ hy _ => hy)
  rw [solution,neumannPotential,he,map_zero]
  exact h₀ ⟨hx,mem_univ _⟩

end NavierStokes.NormalWave
