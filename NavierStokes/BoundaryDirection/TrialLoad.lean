module

public import NavierStokes.BoundaryDirection.MixedMomentum
public import NavierStokes.BoundaryDirection.LinearMomentum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The self-advection of the slow linear solution. -/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ContDiff RealInnerProductSpace
noncomputable section

namespace NavierStokes.Linear.Boundary

open Domain Strong

variable {d : ℕ} {D : Domain d} {G : Background d} {a b t s h δ K R S M : ℝ}

open BoundaryDirection

variable {z : D.gradientGraph (Point d)} {u : ℝ → D.gradientGraph (Point d)}
    {f : D.Path} {r : D.Velocity} {W : Point d → Point d}

theorem SelfAt.representative (hr : SelfAt D z r) (hw : ContDiff ℝ ∞ W)
    (he : ⇑(D.H1Embed z) =ᵐ[D.bulk] W) :
    ⇑r =ᵐ[D.bulk] fun x => fderiv ℝ W x (W x) := by
  have hg := Entry.represents D z hw he
  unfold SelfAt at hr
  filter_upwards [hr,he,ae_all_iff.mpr hg.2.2] with x hx hv hd
  rw [hx,hv]
  conv_rhs => rw [← sum_axis (W x),map_sum]
  simp only [map_smul,hd]

def trialCost (D : Domain d) (hd : d = 2 ∨ d = 3) :=
  max (Entry.driftNorm (E := D.vectorSobolev 2) (V := D.gradientGraph (Point d))
    (H := D.Velocity) (Entry.advect D hd)) 0

theorem trialCost_nonneg (D : Domain d) (hd : d = 2 ∨ d = 3) :
    0 ≤ trialCost D hd := le_max_right _ _

theorem StrongState.convection (hu : StrongState D a b u f R)
    (hd : d = 2 ∨ d = 3) :
    ∃ F : D.Path, TimeBound a b F (trialCost D hd * R^2) ∧
      ∀ᵐ t ∂timeMeasure a b, SelfAt D (u t) (F t) := by
  obtain ⟨U,hU,he⟩ := hu.h2
  have hm := ((Energy.Galerkin.continuous_memLp_two hu.continuous).mono_measure
    (Measure.restrict_mono Ioo_subset_Icc_self le_rfl)).aestronglyMeasurable
  have hc := TimeBound.bilinear (X := D.vectorSobolev 2) (Y := D.gradientGraph (Point d))
    (Z := D.Velocity) (Entry.advect D hd) hU hm hU.nonneg
    ((ae_restrict_mem measurableSet_Ioo).mono fun t ht => hu.h1 t (Ioo_subset_Icc_self ht))
  refine ⟨_,hc.mono ?_,?_⟩
  · rw [sq,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hU.nonneg) hU.nonneg
  filter_upwards [he] with t ht
  have h := Entry.advect_ae D hd (U t) (u t)
  rw [ht] at h
  exact h

end NavierStokes.Linear.Boundary
