module

public import NavierStokes.Control.StrongDependence
public import NavierStokes.Control.DriveJoin
import Mathlib.Tactic.Linarith

/-!
# Prescribing the final time of a smooth vector control

First choose a short control from rest to near the target. Stability
then fixes how close to rest the trajectory must be when it meets this
control. The entire waiting time is treated by the same stability result
applied to the stationary zero solution.
-/

@[expose] public section

open Set MeasureTheory Filter
open scoped ContDiff RealInnerProductSpace Topology

noncomputable section

namespace NavierStokes.Domain

open Pressure

variable {d : ℕ} {D : Domain d} {N : D.VGraph →L[ℝ] D.Velocity →L[ℝ] D.Velocity}
    {Q : Set (Point d)} {a b T : ℝ} {x y z : D.VGraph}

variable {η : ℝ}

theorem drive_stable (hn : Strong.Relative (V := D.VGraph) (H := D.Velocity) D.VEmbed N)
    (Q : Set (Point d)) (x : D.VGraph) : Control.StableFrom (D.Drive N Q) x := by
  intro t ht y h ε hε
  obtain ⟨F,hf,hc,hs,w,r,g,hw,he⟩ := h
  have hm := (bodySlice_memLp D hf.continuous 0 t).mono_measure
    (Measure.restrict_mono Ioo_subset_Icc_self le_rfl)
  obtain ⟨δ,hδ,h⟩ := hw.stable_initial D.VEmbed_isCompactOperator
    D.VEmbed_injective hn ht.le hm hε
  refine ⟨δ,hδ,fun z hz => ?_⟩
  rw [dist_eq_norm] at hz
  obtain ⟨u,v,p,hu,hu'⟩ := h z hz
  refine ⟨u t,⟨F,hf,hc,hs,u,v,p,hu,rfl⟩,?_⟩
  rw [dist_eq_norm,← he]
  exact hu' t (right_mem_Icc.mpr ht.le)

theorem drive_wait (hn : Strong.Relative (V := D.VGraph) (H := D.Velocity) D.VEmbed N)
    (Q : Set (Point d)) : Control.CanWaitNear (D.Drive N Q) 0 := by
  apply Control.canWaitNear_of_path
  intro T hT ε hε
  have hw := Strong.Solution.rest (V := D.VGraph) (H := D.Velocity) D.VEmbed N 0 T
  obtain ⟨δ,hδ,h⟩ := hw.stable_initial D.VEmbed_isCompactOperator
    D.VEmbed_injective hn hT.le MemLp.zero hε
  refine ⟨δ,hδ,fun z hz => ?_⟩
  rw [dist_eq_norm] at hz
  obtain ⟨u,v,p,hu,hu'⟩ := h z hz
  refine ⟨u,hu.initial,fun t ht htT => ?_⟩
  have hu₁ := ((Remainder.Evolution.of_solution hu).restrict le_rfl ht.le htT).to_solution
  rw [hu.initial] at hu₁
  exact ⟨drive_free hu₁ Q,by rw [dist_eq_norm]; exact hu' t ⟨ht.le,htT⟩⟩

theorem ShortDrive.fixed (h : D.ShortDrive N Q)
    (hn : Strong.Relative (V := D.VGraph) (H := D.Velocity) D.VEmbed N)
    (hx : D.Prepared N x) (y : D.VGraph) (hT : 0 < T) (hη : 0 < η) :
    ∃ z, D.Drive N Q T x z ∧ ‖z-y‖ < η := by
  obtain ⟨z,hz,hz'⟩ := Control.prescribed_time (drive_composes D N Q)
    (h x hx 0) (h 0 (D.prepared_zero N) y) (drive_stable hn Q 0) (drive_wait hn Q) hT hη
  exact ⟨z,hz,by rwa [dist_eq_norm] at hz'⟩

theorem ShortDrive.prescribed (h : D.ShortDrive N Q)
    (hn : Strong.Relative (V := D.VGraph) (H := D.Velocity) D.VEmbed N)
    (hx : D.Prepared N x) (y : D.VGraph) (hab : a < b) (hη : 0 < η) :
    ∃ F : Force d, ∃ hf : ContDiff ℝ ∞ F,
      HasCompactSupport F ∧ tsupport F ⊆ Ioo a b ×ˢ Q ∧
        ∃ w r g, Strong.Solution (V := D.VGraph) (H := D.Velocity)
          D.VEmbed N a b x (bodySlice D hf.continuous) w r g ∧ ‖w b-y‖ < η := by
  obtain ⟨z,hz,he⟩ := h.fixed hn hx y (sub_pos.mpr hab) hη
  have hp := hz.translate a
  rw [show a+(b-a) = b by linarith] at hp
  obtain ⟨F,hf,hc,hs,w,r,g,hw,hb⟩ := hp
  exact ⟨F,hf,hc,hs,w,r,g,hw,by rwa [hb]⟩

end NavierStokes.Domain
