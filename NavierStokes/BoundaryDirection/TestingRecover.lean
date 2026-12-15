module

public import NavierStokes.BoundaryDirection.TrialState
public import NavierStokes.BoundaryDirection.MixedRefine
public import NavierStokes.BoundaryDirection.MixedTail
public import NavierStokes.BoundaryDirection.TestingEndpoint
public import NavierStokes.Strong.Restart
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Endpoint recovery for the nonlinear solution with a normal wall trace -/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ContDiff RealInnerProductSpace
noncomputable section

namespace NavierStokes.Linear.Boundary

open Domain Strong BoundaryDirection Pressure NormalWave Real

variable {d : ℕ} {D : Domain d} {G : Background d} {a b t s h δ σ B T L₀ : ℝ}
    {k m : ℕ} {J : Set (Point d)}
    {x : D.VGraph} {U v err : SpaceTime d → Point d}
    (H : WaveStep D J a h σ k m B δ U v err)


theorem trial_late (ht : a+29*h/32 ≤ t) : trialBody H t = 0 := by
  apply D.H1Embed_injective
  rw [map_zero]
  apply Lp.ext
  filter_upwards [trial_ae H t,ae_restrict_mem D.isOpen.measurableSet,
    Lp.coeFn_zero (Point d) 2 D.bulk] with x hx he hz
  have hc : Continuous (fun r => H.E (r,x)) :=
    H.smooth.continuous.comp (continuous_id.prodMk continuous_const)
  have hi : Ioi (a+29*h/32) ⊆ {r | H.E (r,x) = 0} :=
    fun r hr => H.off r (fun h => (not_lt.mpr h.2) hr) x (subset_closure he)
  have hu := closure_minimal hi (isClosed_eq hc continuous_const)
  rw [closure_Ioi] at hu
  exact hx.trans ((hu ht).trans hz.symm)

variable {S W Y A : ℝ} {j : ℕ} (L : LinearStep D G a h σ x v err j S T L₀)
    {w : ℝ → D.VGraph} {e f : D.Path}

theorem trial_last_velocity (H : WaveStep D J a h σ k m B δ U v err)
    (w : ℝ → D.VGraph) (ht : a+29*h/32 ≤ t) :
    D.H1Embed ((L.u+trialBody H+D.toH1Graph ∘ w) t) =
      D.H1Embed (L.u t)+D.massInclusion (w t) := by
  rw [Pi.add_apply,Pi.add_apply,trial_late H ht,add_zero,map_add]
  rfl

theorem trial_corrected_div [NeZero d] (H : WaveStep D J a h σ k m B δ U v err)
    (w : ℝ → D.VGraph) (t : ℝ) :
    D.DivFree (D.H1Embed ((L.u+trialBody H+D.toH1Graph ∘ w) t)) := by
  rw [Pi.add_apply,Pi.add_apply,map_add,map_add]
  exact (D.solenoidal D.carrier).add_mem
    ((D.solenoidal D.carrier).add_mem (L.div t) (trial_div H t))
    (D.divFree_of_mem_H (D.VEmbed_mem (w t)).1)

theorem trial_corrected_trace [NeZero d] (H : WaveStep D J a h σ k m B δ U v err)
    (w : ℝ → D.VGraph) (t : ℝ) :
    ∃ z : D.Wall (Point d), D.HasTrace (D.H1Embed ((L.u+trialBody H+D.toH1Graph ∘ w) t)) z ∧
      ⇑z =ᵐ[D.surface] fun y => H.g (t,y) • D.normal y := by
  obtain ⟨z,hz,he⟩ := trial_trace L H t
  refine ⟨z,?_,he⟩
  rw [Pi.add_apply,map_add]
  have hz' := hz.add (D.VEmbed_mem (w t)).2.zero_trace
  rw [add_zero] at hz'
  exact hz'

theorem trial_initial (H : WaveStep D J a h σ k m B δ U v err) (hσ : 0 < σ)
    (hw : MixedCorrection D G a (a+h) (L.u+trialBody H) (L.e+trialRate H)
      (trialOne H) w e f W Y A) :
    (L.u+trialBody H+D.toH1Graph ∘ w) a = D.toH1Graph x := by
  rw [Pi.add_apply,Pi.add_apply,Function.comp_apply,hw.solve.strong.initial,
    trial_off H (by intro h; linarith [h.1]),L.initial,add_zero]
  change D.toH1Graph x + 0 = _
  exact add_zero _

end NavierStokes.Linear.Boundary
