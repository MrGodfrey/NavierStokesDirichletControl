module

public import NavierStokes.Equations.ShiftTest

/-!
# Time translation of weak equations and energy inequalities

A positive h delays a path by h. The tests are pulled in the opposite
direction, and the pressure is the transpose image. No time regularity
of the pressure is needed.
-/

@[expose] public section

namespace NavierStokes

noncomputable section

open MeasureTheory Set

variable {d : ℕ} {a b : ℝ}

def shiftField {E : Type*} (h : ℝ) (f : SpaceTime d → E) (z : SpaceTime d) : E :=
  f (z.1-h,z.2)

theorem shiftField_scalarForce (h : ℝ) (e : Point d) (ζ : SpaceTime d → ℝ) :
    shiftField h (scalarForce e ζ) = scalarForce e (shiftField h ζ) := rfl

namespace Domain

variable {D : Domain d} {u : D.Path} {f : Force d} {p : D.Pressure a b}

theorem tested_shift (h : ℝ) (i : Fin d) (φ : D.Test (a+h) (b+h)) (t : ℝ) :
    tested (fun r => u (r-h)) (shiftField h f) i φ t =
      tested u f i (D.pullTest h φ) (t-h) := by
  funext x
  simp only [tested, ← D.pullTest_dx, ← D.pullTest_dt, ← D.pullTest_lap, D.pullTest_time,
    shiftField]

theorem Momentum.shift (hp : Momentum u f p) (h : ℝ) :
    Momentum (fun t => u (t-h)) (shiftField h f) (D.shiftPressure h p) := by
  intro i φ
  obtain ⟨hi, ht, he⟩ := hp i (D.pullTest h φ)
  have hs (t : ℝ) := tested_shift (u := u) (f := f) h i φ t
  simp only [hs]
  refine ⟨TimeShift.ae h hi, TimeShift.integrable h ht, ?_⟩
  rw [TimeShift.integral h a b (fun r => ∫ x, tested u f i (D.pullTest h φ) r x ∂D.bulk),
    he, shiftPressure_apply, D.pullTest_dx]

theorem WeakOn.shift (hw : D.WeakOn u a b) (h : ℝ) :
    D.WeakOn (fun t => u (t-h)) (a+h) (b+h) := by
  intro y
  exact (hw y).comp (f := fun r => r-h) ((continuous_id.sub continuous_const).continuousOn)
    (fun _ hx => (TimeShift.mem_Icc h).mpr hx)

theorem TimeH1.shift {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {v : ℝ → D.Bulk E} {g : ℝ → D.Derivs E} (hv : D.TimeH1 v g a b) (h : ℝ) :
    D.TimeH1 (fun t => v (t-h)) (fun t => g (t-h)) (a+h) (b+h) :=
  ⟨TimeShift.memLp h hv.1, TimeShift.memLp h hv.2.1, TimeShift.ae h hv.2.2⟩

theorem power_shift (h t : ℝ) :
    D.power (fun s => u (s-h)) (shiftField h f) t = D.power u f (t-h) := rfl

theorem EnergyFrom.shift {g : ℝ → D.Derivs (Point d)} (he : D.EnergyFrom u g f a b)
    (h : ℝ) : D.EnergyFrom (fun s => u (s-h)) (fun s => g (s-h)) (shiftField h f)
      (a+h) (b+h) := by
  intro t ht
  have H := he (t-h) ((TimeShift.mem_Icc h).mpr ht)
  rw [← TimeShift.integral_Ioc h a (t-h) (fun r => ‖g r‖ ^ 2),
    ← TimeShift.integral_Ioc h a (t-h) (D.power u f), sub_add_cancel] at H
  simp only [add_sub_cancel_right]
  exact H

theorem LerayHopf.shift {x : D.Velocity} (hu : D.LerayHopf x f u a b) (h : ℝ) :
    D.LerayHopf x (shiftField h f) (fun t => u (t-h)) (a+h) (b+h) where
  initial := by rw [add_sub_cancel_right, hu.initial]
  strong_initial := TimeShift.continuousWithinAt h hu.strong_initial
  weak := hu.weak.shift h
  values := fun t ht => hu.values (t-h) ((TimeShift.mem_Icc h).mpr ht)
  bounded := TimeShift.memLp h hu.bounded
  dirichlet := TimeShift.ae h hu.dirichlet
  momentum := by
    obtain ⟨q, hq⟩ := hu.momentum
    exact ⟨_, hq.shift h⟩
  spatial_work := TimeShift.ae h hu.spatial_work
  work := TimeShift.integrable h hu.work
  energy := by
    obtain ⟨g, hg, he, hs⟩ := hu.energy
    refine ⟨_, hg.shift h, he.shift h, ?_⟩
    filter_upwards [TimeShift.ae h hs] with t ht
    simpa only [sub_add_cancel] using ht.shift h

theorem Free.shift (hu : D.Free u a b) (h : ℝ) : D.Free (fun t => u (t-h)) (a+h) (b+h) := by
  unfold Free at *
  simp only [add_sub_cancel_right]
  exact hu.shift h

end Domain
end
end NavierStokes
