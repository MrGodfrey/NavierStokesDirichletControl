module

public import NavierStokes.Equations.Join
public import NavierStokes.Equations.JoinControl
public import NavierStokes.Equations.BoundaryDensity

/-!
# Prescribed terminal time after exact tracking

The last segment is selected before the time needed to stop the initial
trajectory. For an interior control and a V target, it is enough that
one free solution from that target returns arbitrarily close in H¹ at
arbitrarily early times. The endpoint can depend on the tolerance.
No global strong solution or backward solution is needed.
-/

@[expose] public section

namespace NavierStokes
open Set Control

variable {d : ℕ} {D : Domain d} {e : Point d} {ω : Set (Point d)}
  {x y z : D.Velocity} {T : ℝ}

theorem InteriorControl.enlarge {a b s t : ℝ} {ζ : SpaceTime d → ℝ}
    (h : InteriorControl ω s t ζ) (ha : a ≤ s) (hb : t ≤ b) :
    InteriorControl ω a b ζ :=
  ⟨h.1,h.2.1,h.2.2.trans (prod_mono (Ioo_subset_Ioo ha hb) Subset.rfl)⟩

namespace Domain

def InteriorReach (D : Domain d) (ω : Set (Point d)) (e : Point d)
    (t : ℝ) (x y : D.Velocity) : Prop :=
  ∃ (ζ : SpaceTime d → ℝ) (u : D.Path), InteriorControl ω 0 t ζ ∧
    D.LerayHopf x (scalarForce e ζ) u 0 t ∧ u t = y

theorem interiorReach_composes (D : Domain d) (ω : Set (Point d)) (e : Point d) :
    Composes (D.InteriorReach ω e) := by
  rintro s t hs ht x y z ⟨ζ,u,hζ,hu,huy⟩ ⟨η,v,hη,hv,hvz⟩
  have hvs := hv.shift s
  have hηs := hη.shift s
  rw [zero_add,add_comm t s] at hvs hηs
  change D.LerayHopf y (scalarForce e (shiftField s η)) (fun r => v (r-s)) s (s+t) at hvs
  have he : u s = (fun r => v (r-s)) s := huy.trans hvs.initial.symm
  have hl : s < s+t := lt_add_of_pos_right _ ht
  have hsum := hζ.join hηs hs.le hl.le
  have hc : Continuous (scalarForce e (ζ+shiftField s η)) :=
    hsum.1.continuous.smul continuous_const
  refine ⟨_,_,hsum,(hu.add_later_control hηs).join
    (hvs.add_earlier_control hζ) hs.le hl.le he hc,?_⟩
  rw [joinPath_right hl,add_sub_cancel_left,hvz]

/-- A local initial-time estimate for the unforced equation, requested
only for individual V data. -/
def InitialH1Recovery (D : Domain d) : Prop :=
  ∀ y ∈ D.V, ∀ L ε : ℝ, 0 < L → 0 < ε →
    ∃ t ∈ Ioo 0 L, ∃ v : D.Path, D.Free v 0 t ∧ v 0 = y ∧ D.SmallH1 (v t-y) ε

end Domain

namespace Targets

variable (hd : d = 2 ∨ d = 3) (he : ‖e‖ = 1) (hω : D.IsInteriorControl ω)

include hd he hω

theorem InteriorTracking.reach (track : InteriorTracking) (hx : x ∈ D.H) {v : D.Path}
    (hv : D.Free v 0 T) (hT : 0 < T) : D.InteriorReach ω e T x (v T) := by
  obtain ⟨ζ,u,hζ,hu,h⟩ := track d hd D e he ω hω (T/2) T
    (half_pos hT) (half_lt_self hT) x hx v hv
  exact ⟨ζ,u,hζ.enlarge le_rfl (half_lt_self hT).le,hu,h T (right_mem_Icc.mpr
    (half_lt_self hT).le)⟩

theorem InteriorTracking.reach_near (track : InteriorTracking) (hx : x ∈ D.H)
    (recover : D.InitialH1Recovery) (hT : 0 < T) (y : D.Velocity) (hy : y ∈ D.V)
    (η : ℝ) (hη : 0 < η) :
    ∃ w, D.InteriorReach ω e T x w ∧ dist w y < η ∧ D.SmallH1 (w-y) η := by
  obtain ⟨t,ht,v,hv,_,hs⟩ := recover y hy T η hT hη
  have h := sub_pos.mpr ht.2
  have hstop : D.InteriorReach ω e (T-t) x 0 :=
    track.reach hd he hω hx (D.free_zero 0 _) h
  have hlast := track.reach hd he hω D.zero_mem_V.1 hv ht.1
  have hfull := D.interiorReach_composes ω e h ht.1 hstop hlast
  rw [sub_add_cancel] at hfull
  exact ⟨_,hfull,hs.dist_lt,hs⟩

theorem InteriorTracking.approximation (track : InteriorTracking) (hx : x ∈ D.H)
    (recover : D.InitialH1Recovery) (hT : 0 < T) (hy : y ∈ D.H)
    {η : ℝ} (hη : 0 < η) : D.InteriorApproximation ω e x y T η := by
  rw [← track.dense hd D e he ω hω] at hy
  obtain ⟨w,⟨ζ,u,hζ,hu,hw⟩,he,hmore⟩ :=
    extend_target (P := D.InteriorReach ω e T x) (extra := fun u y η => D.SmallH1 (u-y) η)
      (track.reach_near hd he hω hx recover hT) hy hη
  subst w
  rw [dist_eq_norm] at he
  exact ⟨ζ,u,hζ,hu,he,hmore⟩

omit hd he hω in
theorem interiorDensity_of_tracking (track : InteriorTracking)
    (recover : ∀ d : ℕ, d = 2 ∨ d = 3 → ∀ D : Domain d, D.InitialH1Recovery) :
    InteriorDensity := by
  intro d hd D e he ω hω T hT x hx y hy η hη
  exact track.approximation hd he hω hx (recover d hd D) hT hy hη

omit hd he hω in
theorem boundaryDensity_of_tracking_and_ramp (track : BoundaryTracking) (inner : InteriorTracking)
    (solve : ∀ d : ℕ, d = 2 ∨ d = 3 → ∀ (D : Domain d) (Γ : Set (Point d)),
      D.IsPatch Γ → ∃ F : D.Velocity → D.VDual, D.RampSolutions Γ F) :
    BoundaryDensity :=
  boundaryDensity_of_tracking track (fun _ hd D => inner.localFreeOnV hd D)
    (fun _ _ D Γ _ => D.normalReach_composes Γ) solve

end Targets
end NavierStokes
