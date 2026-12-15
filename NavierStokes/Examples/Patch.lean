module

public import NavierStokes.Examples.Vortex
public import NavierStokes.Pressure.TestPathLoad
import Mathlib.Tactic.NormNum

/-! # The proper-subpatch case of Theorem 1.1

A real smooth wall control has zero total flux at every time, including
outside the observation interval. We also instantiate the theorem on a
proper open hemisphere for nonzero data in the energy space. -/

@[expose] public section

open Set MeasureTheory
open scoped ContDiff RealInnerProductSpace
noncomputable section

namespace NavierStokes.Examples

open Domain Metric

variable {d : ℕ} {D : Domain d} {g : ℝ → D.Wall ℝ} {u : D.Path}
  {Γ Γ₀ : Set (Point d)} {x : D.Velocity} {a τ T : ℝ}

theorem smooth_flux [NeZero d] (hc : D.NormalControlled Γ x g u a T)
    (hs : D.SmoothBoundaryControl Γ₀ a τ g) (ht : τ ≤ T) (t : ℝ) :
    Integrable (g t) D.surface ∧ (∫ y, g t y ∂D.surface) = 0 := by
  refine ⟨(Lp.memLp _).integrable (by norm_num),?_⟩
  by_cases hw : t ∈ Ioo a τ
  · obtain ⟨w,hw',_,_,he⟩ := hs
    have h := continuous_parametric_integral_of_continuous (μ := D.surface)
      (f := fun (s : ℝ) (y : Point d) => w (s,y)) hw'.continuous D.compact_boundary
    rw [Measure.restrict_eq_self_of_ae_mem D.ae_boundary] at h
    have hh : (fun s => ∫ y, w (s,y) ∂D.surface) =ᵐ[timeMeasure a T] fun _ => 0 := by
      filter_upwards [hc.flux] with r hr
      exact (integral_congr_ae (he r).symm).trans hr.2
    have h₀ := Measure.eqOn_of_ae_eq (μ := volume) (s := Ioo a T) hh
      h.continuousOn continuousOn_const (by rw [isOpen_Ioo.interior_eq]; exact subset_closure)
    exact (integral_congr_ae (he t)).trans (h₀ ⟨hw.1,hw.2.trans_le ht⟩)
  rw [hs.zero_outside hw]
  exact integral_eq_zero_of_ae (Lp.coeFn_zero _ _ _)

/-- The subpatch is chosen in advance, independently of the reference path. -/
theorem hemisphere_tracking {i j : Fin d} (hij : i ≠ j) (hd : d = 2 ∨ d = 3)
    {n : Point d} (hn : ‖n‖ = 1) (hτ : 0 < τ) (hT : τ < T)
    (v : (unitBall d).Path) (hv : (unitBall d).Free v 0 T) :
    let D := unitBall d
    let Γ := frontier D.carrier
    let x := swirlVelocity i j
    x ∈ D.H ∧ x ≠ 0 ∧ hemisphere n ⊂ Γ ∧ ∃ (g : ℝ → D.Wall ℝ) (u : D.Path),
      D.NormalControlled Γ x g u 0 T ∧ D.SmoothBoundaryControl (hemisphere n) 0 τ g ∧
      (∀ t, D.OffPatchZero (hemisphere n) (g t) ∧ (∫ y, g t y ∂D.surface) = 0) ∧
      (∀ t ∉ Ioo 0 τ, g t = 0) ∧ ∀ t ∈ Icc τ T, u t = v t := by
  intro D Γ x
  have : NeZero d := ⟨by omega⟩
  obtain ⟨hx,hne⟩ := swirl_data hij
  obtain ⟨hΓ,hP,_,hp⟩ := ball_patches hn
  obtain ⟨g,u,hu,hg,he⟩ := (boundaryTracking d hd D Γ hΓ τ T hτ hT x v hv).2 hx
    (hemisphere n) hP hp.1
  exact ⟨hx,hne,hp,g,u,hu,hg,fun t => ⟨hg.off_patch t,(smooth_flux hu hg hT.le t).2⟩,
    fun _ ht => hg.zero_outside ht,he⟩

end NavierStokes.Examples
