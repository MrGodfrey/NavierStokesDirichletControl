module

public import NavierStokes.Equations.Normal
public import NavierStokes.Equations.Restrict
public import NavierStokes.Control.BoundaryTiming
import Mathlib.Tactic.Linarith

/-!
# Consequences of exact tracking for the solution spaces

First we record necessary density statements, obtained using only a
zero reference. We also give a short approach to a projected state.
Only **one local weak free solution** from each V datum is needed for
this part. No interval of strong solutions is assumed.
-/

@[expose] public section

open Set MeasureTheory
open scoped RealInnerProductSpace

namespace NavierStokes

variable {d : ℕ} {D : Domain d} {Γ : Set (Point d)} {T τ : ℝ}

namespace Domain

noncomputable section

variable (D)

/-- A genuine boundary segment ending strongly at the recorded L² value. -/
def NormalReach (Γ : Set (Point d)) (t : ℝ) (x y : D.Velocity) : Prop :=
  ∃ (g : ℝ → D.Wall ℝ) (u : D.Path), D.NormalControlled Γ x g u 0 t ∧
    ContinuousWithinAt u (Icc 0 t) t ∧ u t = y

theorem normalReach_zero (Γ : Set (Point d)) (t : ℝ) : D.NormalReach Γ t 0 0 :=
  ⟨0, 0, D.normalControlled_zero _ _ _, continuousWithinAt_const, rfl⟩

/-- The pressure-free tests only see the projection onto the closure of V.
No a priori identification of this closed space with H is required. -/
def projectV : D.Velocity →L[ℝ] D.Velocity := D.VSpace.topologicalClosure.starProjection

theorem projectV_mem (y : D.Velocity) : D.projectV y ∈ closure D.V :=
  D.VSpace.topologicalClosure.starProjection_apply_mem y

theorem projectV_fixed {y : D.Velocity} (hy : y ∈ D.V) : D.projectV y = y :=
  Submodule.starProjection_eq_self_iff.mpr (subset_closure hy)

theorem projectV_pairing (y : D.Velocity) {v : D.Velocity} (hv : v ∈ D.V) :
    ⟪v,D.projectV y⟫ = ⟪v,y⟫ := by
  have h : y - D.projectV y ∈ D.VSpace.topologicalClosure.orthogonal :=
    Submodule.sub_starProjection_mem_orthogonal _
  have e := (Submodule.mem_orthogonal _ _).mp h v (subset_closure hv)
  exact (sub_eq_zero.mp ((inner_sub_right _ _ _).symm.trans e)).symm

theorem dist_projectV {v : D.Velocity} (hv : v ∈ D.V) (y : D.Velocity) :
    dist v (D.projectV y) = ‖D.projectV (v-y)‖ := by
  rw [dist_eq_norm, map_sub, D.projectV_fixed hv]

/-- This local existence assertion is needed only for the lemma on
approaching a projected state. The end time may depend on y. -/
def LocalFreeOnV : Prop :=
  ∀ y ∈ D.V, ∃ b : ℝ, 0 < b ∧ ∃ v : D.Path, D.Free v 0 b ∧ v 0 = y

variable {D}

/-- Agreement on a terminal interval transfers strong terminal continuity. -/
theorem continuous_terminal_of_tail {u v : D.Path} (ht : τ < T)
    (hc : ContinuousWithinAt v (Icc 0 T) T) (he : EqOn u v (Icc τ T)) :
    ContinuousWithinAt u (Icc 0 T) T := by
  refine hc.congr_of_eventuallyEq ?_ (he (right_mem_Icc.mpr ht.le))
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds ht)]
    with r hr hr'
  exact he ⟨le_of_lt hr', hr.2⟩

end
end Domain

namespace Targets

variable (hd : d = 2 ∨ d = 3) (hΓ : D.IsPatch Γ)

include hd hΓ

theorem BoundaryTracking.stop (track : BoundaryTracking) {x : D.Velocity}
    (hx : x ∈ D.L2Gamma Γ) (hT : 0 < T) : D.NormalReach Γ T x 0 := by
  obtain ⟨g,u,hu,he⟩ := (track d hd D Γ hΓ (T/2) T (half_pos hT) (half_lt_self hT) x 0
    (D.free_zero _ _)).1 hx
  have he' : EqOn u 0 (Icc (T/2) T) := fun _ hr => he _ hr
  exact ⟨g, u, hu, Domain.continuous_terminal_of_tail (half_lt_self hT)
    continuousWithinAt_const he', he T (right_mem_Icc.mpr (half_lt_self hT).le)⟩

/-- The density of normal fields is logically necessary for tracking
on the full initial data space. -/
theorem BoundaryTracking.normal_dense (track : BoundaryTracking) :
    closure (D.VNormal Γ) = D.L2Gamma Γ := by
  refine le_antisymm (closure_mono (D.VNormal_subset_VGamma Γ)) ?_
  intro x hx
  obtain ⟨_,_,h,_⟩ := track.stop hd hΓ hx zero_lt_one
  exact h.initial_mem_closure zero_lt_one

theorem BoundaryTracking.from_rest (track : BoundaryTracking)
    {v : D.Path} (hv : D.Free v 0 T) (hc : ContinuousWithinAt v (Icc 0 T) T)
    (hT : 0 < T) : D.NormalReach Γ T 0 (v T) := by
  obtain ⟨g,u,hu,he⟩ := (track d hd D Γ hΓ (T/2) T (half_pos hT) (half_lt_self hT)
    0 v hv).1 (D.zero_mem_L2Gamma Γ)
  have he' : EqOn u v (Icc (T/2) T) := fun _ hr => he _ hr
  exact ⟨g, u, hu, Domain.continuous_terminal_of_tail (half_lt_self hT) hc he',
    he T (right_mem_Icc.mpr (half_lt_self hT).le)⟩

/-- Choose an arbitrarily early strong time of a *weak* reference path.
The tracking solution then has terminal value in V with strong continuity. -/
theorem BoundaryTracking.short (track : BoundaryTracking) (free : D.LocalFreeOnV)
    {w : D.Velocity} (hw : w ∈ closure D.V) {L ε : ℝ} (hL : 0 < L) (hε : 0 < ε) :
    ∃ t : ℝ, 0 < t ∧ t < L ∧ ∃ v ∈ D.V, D.NormalReach Γ t 0 v ∧ dist v w < ε := by
  obtain ⟨y,hy,hy'⟩ := Metric.mem_closure_iff.mp hw (ε/2) (half_pos hε)
  obtain ⟨b,hb,U,hU,h0⟩ := free y hy
  have h : D.LerayHopf (U 0) 0 U 0 b := hU
  obtain ⟨δ,hδ,hnear⟩ := Metric.continuousWithinAt_iff.mp h.strong_initial (ε/2) (half_pos hε)
  have hp := lt_min hL (lt_min hb hδ)
  obtain ⟨t,ht,hv,hc,_⟩ := exists_time h.restart_ae le_rfl hp
    ((min_le_right _ _).trans (min_le_left _ _))
  obtain ⟨htL,hbδ⟩ := lt_min_iff.mp ht.2
  obtain ⟨htb,htδ⟩ := lt_min_iff.mp hbδ
  have hclose := hnear ⟨ht.1.le,htb.le⟩ (by rwa [Real.dist_eq, sub_zero, abs_of_pos ht.1])
  rw [h0] at hclose
  rw [dist_comm] at hy'
  exact ⟨t, ht.1, htL, U t, hv, track.from_rest hd hΓ (h.shorten htb.le)
    (hc.mono (Icc_subset_Icc le_rfl htb.le)) ht.1, (dist_triangle _ y _).trans_lt (by linarith)⟩

omit hΓ in
theorem InteriorTracking.dense (track : InteriorTracking) (D : Domain d) (e : Point d)
    (he : ‖e‖ = 1) (ω₀ : Set (Point d)) (hω : D.IsInteriorControl ω₀) :
    closure D.V = D.H := by
  refine le_antisymm D.closure_V_subset_H ?_
  intro x hx
  obtain ⟨_,u,_,hu,_⟩ := track d hd D e he ω₀ hω (1/2) 1
    (half_pos zero_lt_one) (half_lt_self zero_lt_one) x hx 0 (D.free_zero _ _)
  rw [← hu.initial]
  exact hu.mem_closure_V zero_lt_one (left_mem_Icc.mpr zero_le_one)

end Targets
end NavierStokes
