module

public import NavierStokes.Potential.MotionGradient
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! # Pointwise strong Navier–Stokes operator

The Laplacian uses the closed fluid domain. In its interior it agrees
with the Euclidean Laplacian. For smooth fields the operator has a
jointly smooth representative on the closed cylinder. -/

@[expose] public section

open Set Filter Topology
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace NavierStokes.Domain

variable {d : ℕ} (D : Domain d)
  {U : ℝ → Point d → Point d} {p : ℝ → Point d → ℝ} {x : Point d}

def vectorLaplace (A : Point d → Point d) (x : Point d) : Point d :=
  ∑ i, fderivWithin ℝ (fun y => fderivWithin ℝ A (closure D.carrier) y (axis i))
    (closure D.carrier) x (axis i)

def pointNS (U : ℝ → Point d → Point d) (p : ℝ → Point d → ℝ) (t : ℝ) (x : Point d) :
    Point d :=
  deriv (fun s => U s x) t - D.vectorLaplace (U t) x +
    fderiv ℝ (U t) x (U t x) + gradient (p t) x

def closedNS (U : ℝ → Point d → Point d) (p : ℝ → Point d → ℝ) (t : ℝ) (x : Point d) :
    Point d :=
  deriv (fun s => U s x) t - D.vectorLaplace (U t) x +
    fderivWithin ℝ (U t) (closure D.carrier) x (U t x) +
      gradientWithin (p t) (closure D.carrier) x

theorem closedNS_eq (U : ℝ → Point d → Point d) (p : ℝ → Point d → ℝ)
    (t : ℝ) (hx : x ∈ D.carrier) : D.closedNS U p t x = D.pointNS U p t x := by
  simp only [closedNS,pointNS,gradientWithin,gradient,
    fderivWithin_of_mem_nhds (mem_of_superset (D.isOpen.mem_nhds hx) subset_closure)]

theorem vectorLaplace_eq (A : Point d → Point d) (hx : x ∈ D.carrier) :
    D.vectorLaplace A x =
      ∑ i, fderiv ℝ (fun y => fderiv ℝ A y (axis i)) x (axis i) := by
  apply Finset.sum_congr rfl
  intro i _
  have he : (fun y => fderivWithin ℝ A (closure D.carrier) y (axis i)) =ᶠ[𝓝 x]
      (fun y => fderiv ℝ A y (axis i)) := by
    filter_upwards [D.isOpen.mem_nhds hx] with y hy
    rw [fderivWithin_of_mem_nhds (mem_of_superset (D.isOpen.mem_nhds hy) subset_closure)]
  rw [fderivWithin_of_mem_nhds (mem_of_superset (D.isOpen.mem_nhds hx) subset_closure),
    he.fderiv_eq]

theorem vectorLaplace_joint
    (h : ContDiffOn ℝ ∞ (Function.uncurry U) (univ ×ˢ closure D.carrier)) :
    ContDiffOn ℝ ∞ (fun z : SpaceTime d => D.vectorLaplace (U z.1) z.2)
      (univ ×ˢ closure D.carrier) := by
  unfold vectorLaplace
  apply ContDiffOn.sum
  intro i _
  exact (ReturnMotion.spatial_diff_smooth
    (F := fun t y => fderivWithin ℝ (U t) (closure D.carrier) y (axis i))
    ((ReturnMotion.spatial_diff_smooth h).clm_apply contDiffOn_const)).clm_apply contDiffOn_const

theorem timeDeriv_joint {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : ℝ → Point d → E}
    (h : ContDiffOn ℝ ∞ (Function.uncurry G) (univ ×ˢ closure D.carrier)) :
    ContDiffOn ℝ ∞ (fun z : SpaceTime d => deriv (fun s => G s z.2) z.1)
      (univ ×ˢ closure D.carrier) := by
  apply ((h.fderivWithin (uniqueDiffOn_univ.prod D.uniqueDiffOn_closure)
    (by simp : ∞ + 1 ≤ ∞)).clm_apply (contDiffOn_const (c := ((1,0) : SpaceTime d)))).congr
  rintro ⟨t,x⟩ hx
  exact ((h.differentiableOn (by simp) (t,x) hx).hasFDerivWithinAt.comp_hasDerivAt
    t (f := fun s => (s,x)) (f' := (1,0)) ((hasDerivAt_id' t).prodMk (hasDerivAt_const t x))
    (Eventually.of_forall fun _ => ⟨mem_univ _,hx.2⟩)).deriv

theorem closedNS_joint
    (h : ContDiffOn ℝ ∞ (Function.uncurry U) (univ ×ˢ closure D.carrier))
    (hp : D.ScalarFamily p) :
    ContDiffOn ℝ ∞ (Function.uncurry (D.closedNS U p)) (univ ×ˢ closure D.carrier) :=
  (((D.timeDeriv_joint h).sub (D.vectorLaplace_joint h)).add
    ((ReturnMotion.spatial_diff_smooth h).clm_apply h)).add hp.gradient_smooth

end NavierStokes.Domain
