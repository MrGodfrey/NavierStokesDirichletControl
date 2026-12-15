module

public import NavierStokes.Equations.ShiftWeak

/-!
# Translation of the controlled solution classes

A shift h is arbitrary in sign. Values at the translated endpoints use
the original path, and the wall support is taken relative to the full
spacetime wall as in the target statement.
-/

@[expose] public section

namespace NavierStokes

noncomputable section

open Set MeasureTheory
open scoped ContDiff

variable {d : ℕ} {a b : ℝ} {w : SpaceTime d → ℝ}

theorem shiftField_eq (h : ℝ) (w : SpaceTime d → ℝ) :
    shiftField h w = w ∘ Homeomorph.subRight ((h,0) : SpaceTime d) := by
  funext z
  change w (z.1-h,z.2) = w (z.1-h,z.2-0)
  rw [sub_zero]

theorem shiftField_smooth (hw : ContDiff ℝ ∞ w) (h : ℝ) : ContDiff ℝ ∞ (shiftField h w) :=
  hw.comp ((contDiff_fst.sub contDiff_const).prodMk contDiff_snd)

theorem shiftField_compact (hw : HasCompactSupport w) (h : ℝ) :
    HasCompactSupport (shiftField h w) := by
  rw [shiftField_eq]
  exact hw.comp_homeomorph _

theorem InteriorControl.shift {ω₀ : Set (Point d)} (hc : InteriorControl ω₀ a b w) (h : ℝ) :
    InteriorControl ω₀ (a+h) (b+h) (shiftField h w) := by
  refine ⟨shiftField_smooth hc.1 h, shiftField_compact hc.2.1 h, ?_⟩
  rw [shiftField_eq, tsupport_comp_eq_preimage]
  intro z hz
  have ht : z.1-h ∈ Ioo a b ∧ z.2-0 ∈ ω₀ := hc.2.2 hz
  rw [sub_zero] at ht
  exact ⟨(TimeShift.mem_Ioo h).mp ht.1, ht.2⟩

namespace Domain

variable {D : Domain d} {Γ : Set (Point d)} {x : D.Velocity} {g : ℝ → D.Wall ℝ} {u : D.Path}

theorem WeakControlled.shift (hu : D.WeakControlled Γ x u a b) (h : ℝ) :
    D.WeakControlled Γ x (fun t => u (t-h)) (a+h) (b+h) where
  initial := by rw [add_sub_cancel_right, hu.initial]
  strong_initial := TimeShift.continuousWithinAt h hu.strong_initial
  weak := hu.weak.shift h
  values := fun t ht => hu.values (t-h) ((TimeShift.mem_Icc h).mpr ht)
  spatial := by
    obtain ⟨v, hv⟩ := hu.spatial
    exact ⟨_, hv.shift h⟩
  admissible := TimeShift.ae h hu.admissible
  momentum := by
    obtain ⟨q, hq⟩ := hu.momentum
    exact ⟨_, hq.shift h⟩

theorem TimeTraceHalf.shift (hg : D.TimeTraceHalf g a b) (h : ℝ) :
    D.TimeTraceHalf (fun t => g (t-h)) (a+h) (b+h) := by
  obtain ⟨hm, v, w, hv, ht⟩ := hg
  exact ⟨TimeShift.memLp h hm, _, _, hv.shift h, TimeShift.ae h ht⟩

theorem NormalControlled.shift (hu : D.NormalControlled Γ x g u a b) (h : ℝ) :
    D.NormalControlled Γ x (fun t => g (t-h)) (fun t => u (t-h)) (a+h) (b+h) where
  toWeakControlled := hu.toWeakControlled.shift h
  regular := hu.regular.shift h
  off_patch := TimeShift.ae h hu.off_patch
  flux := TimeShift.ae h hu.flux
  normal := TimeShift.ae h hu.normal

theorem wallSupport_shift (D : Domain d) (w : SpaceTime d → ℝ) (h : ℝ) :
    D.wallSupport (shiftField h w) =
      (Homeomorph.subRight ((h,0) : SpaceTime d)) ⁻¹' D.wallSupport w := by
  unfold wallSupport
  rw [Homeomorph.preimage_closure]
  congr 1
  ext z
  change (z.2 ∈ frontier D.carrier ∧ w (z.1-h,z.2) ≠ 0) ↔
    (z.2-0 ∈ frontier D.carrier ∧ w (z.1-h,z.2-0) ≠ 0)
  rw [sub_zero]

theorem SmoothBoundaryControl.shift (hg : D.SmoothBoundaryControl Γ a b g) (h : ℝ) :
    D.SmoothBoundaryControl Γ (a+h) (b+h) (fun t => g (t-h)) := by
  obtain ⟨w, hd, hc, hs, he⟩ := hg
  refine ⟨shiftField h w, shiftField_smooth hd h, shiftField_compact hc h, ?_,
    fun t => he (t-h)⟩
  rw [wallSupport_shift]
  intro z hz
  have ht : z.1-h ∈ Ioo a b ∧ z.2-0 ∈ Γ := hs hz
  rw [sub_zero] at ht
  exact ⟨(TimeShift.mem_Ioo h).mp ht.1, ht.2⟩

end Domain
end
end NavierStokes
