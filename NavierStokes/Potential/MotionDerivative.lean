module

public import NavierStokes.Potential.MotionInverse
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! # Time and space derivatives in the moving frame -/

@[expose] public section

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace NavierStokes.Domain.ReturnMotion

variable {d : ℕ} {D : Domain d} {B C K : Set (Point d)}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {G : ℝ → Point d → E} {x : Point d}

theorem smooth_at (h : ContDiffOn ℝ ∞ (Function.uncurry G) (univ ×ˢ closure D.carrier))
    (t : ℝ) (hx : x ∈ D.carrier) : ContDiffAt ℝ ∞ (Function.uncurry G) (t,x) :=
  h.contDiffAt (mem_of_superset ((isOpen_univ.prod D.isOpen).mem_nhds
    (show (t,x) ∈ univ ×ˢ D.carrier from ⟨mem_univ _,hx⟩)) (prod_mono (Subset.refl _) subset_closure))

theorem spatial_partial {t : ℝ} (h : DifferentiableAt ℝ (Function.uncurry G) (t,x)) :
    HasFDerivAt (G t) ((fderiv ℝ (Function.uncurry G) (t,x)).comp
      (ContinuousLinearMap.inr ℝ ℝ (Point d))) x := by
  have hd : HasFDerivAt (fun y : Point d => (t,y))
      (ContinuousLinearMap.inr ℝ ℝ (Point d)) x :=
    (hasFDerivAt_const t x).prodMk (hasFDerivAt_id (𝕜 := ℝ) (x := x))
  exact h.hasFDerivAt.comp x hd

theorem time_partial {t : ℝ} (h : DifferentiableAt ℝ (Function.uncurry G) (t,x)) :
    HasDerivAt (fun s => G s x) (fderiv ℝ (Function.uncurry G) (t,x) (1,0)) t :=
  h.hasFDerivAt.comp_hasDerivAt t (f := fun s => (s,x)) (f' := (1,0)) ((hasDerivAt_id' t).prodMk (hasDerivAt_const t x))

theorem moving_partial {t : ℝ} {γ : ℝ → Point d} {v : Point d}
    (h : DifferentiableAt ℝ (Function.uncurry G) (t,γ t)) (hγ : HasDerivAt γ v t) :
    HasDerivAt (fun s => G s (γ s))
      (deriv (fun s => G s (γ t)) t + fderiv ℝ (G t) (γ t) v) t := by
  rw [(time_partial h).deriv,(spatial_partial h).fderiv]
  have he : (1,v) = ((1,0) : SpaceTime d) + (0,v) := by simp
  have he' := h.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id' t).prodMk hγ)
  rw [he,map_add] at he'
  exact he'

/-- Commute differentiation in the spatial direction with time differentiation. -/
theorem spatial_hasDerivAt
    (h : ContDiffOn ℝ ∞ (Function.uncurry G) (univ ×ˢ closure D.carrier))
    (t : ℝ) (hx : x ∈ D.carrier) (v : Point d) :
    HasDerivAt (fun s => fderiv ℝ (G s) x v)
      (fderiv ℝ (fun y => deriv (fun s => G s y) t) x v) t := by
  let H := fun (w : SpaceTime d) (p : SpaceTime d) => fderiv ℝ (Function.uncurry G) p w
  have h0 := smooth_at h t hx
  have hd := (h0.fderiv_right (by simp : ∞ + 1 ≤ ∞)).differentiableAt (by simp)
  have dh (w) : DifferentiableAt ℝ (H w) (t,x) :=
    hd.clm_apply (differentiableAt_const w)
  have hs : (fun y => deriv (fun s => G s y) t) =ᶠ[𝓝 x] (Function.curry (H (1,0)) t) := by
    filter_upwards [D.isOpen.mem_nhds hx] with y hy
    exact (time_partial ((smooth_at h t hy).differentiableAt (by simp))).deriv
  have ht : (fun s => fderiv ℝ (G s) x v) =ᶠ[𝓝 t] (fun s => H (0,v) (s,x)) := by
    apply Eventually.of_forall
    intro s
    dsimp only
    rw [(spatial_partial ((smooth_at h s hx).differentiableAt (by simp))).fderiv]
    rfl
  rw [hs.fderiv_eq (𝕜 := ℝ),
    (spatial_partial (G := Function.curry (H (1,0))) (dh (1,0))).fderiv]
  have he : fderiv ℝ (H (1,0)) (t,x) (0,v) = fderiv ℝ (H (0,v)) (t,x) (1,0) := by
    unfold H
    rw [fderiv_clm_apply hd (differentiableAt_const _),
      fderiv_clm_apply hd (differentiableAt_const _)]
    simpa using (h0.isSymmSndFDerivAt (by simp)).eq (0,v) (1,0)
  change HasDerivAt _ (fderiv ℝ (H (1,0)) (t,x) (0,v)) t
  rw [he]
  exact (time_partial (G := Function.curry (H (0,v))) (dh (0,v))).congr_of_eventuallyEq ht

variable (M : D.ReturnMotion B C K)

theorem DX_interior (t : ℝ) (hx : x ∈ D.carrier) :
    M.DX t x = fderiv ℝ (M.X t) x :=
  fderivWithin_of_mem_nhds (mem_of_superset (D.isOpen.mem_nhds hx) subset_closure)

/-- The spatial Jacobian of the flow solves the linearized equation. -/
theorem linearized (t : ℝ) (hx : x ∈ D.carrier) (v : Point d) :
    HasDerivAt (fun s => M.DX s x v)
      (fderiv ℝ (M.U t) (M.X t x) (M.DX t x v)) t := by
  have he : (fun y => deriv (fun s => M.X s y) t) =ᶠ[𝓝 x] (M.U t ∘ M.X t) := by
    filter_upwards [D.isOpen.mem_nhds hx] with y hy
    exact (M.flow.deriv y (subset_closure hy) t).deriv
  have hX := M.flow.smooth M.generated.wall
  have hd := spatial_hasDerivAt hX t hx v
  have hU := smooth_at M.generated.wall.smooth t (M.flow.interior M.generated.wall t hx)
  rw [he.fderiv_eq (𝕜 := ℝ), fderiv_comp x
    (spatial_partial (hU.differentiableAt (by simp))).differentiableAt
    (spatial_partial ((smooth_at hX t hx).differentiableAt (by simp))).differentiableAt] at hd
  simp_rw [M.DX_interior _ hx]
  exact hd

end NavierStokes.Domain.ReturnMotion
