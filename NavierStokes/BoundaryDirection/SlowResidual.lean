module

public import NavierStokes.BoundaryDirection.TraceCorrection
public import NavierStokes.Potential.MotionResidual
public import NavierStokes.Potential.MotionSurface
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The slow perturbation and its pointwise residual -/

@[expose] public section

open Set Filter
open scoped ContDiff RealInnerProductSpace Topology
noncomputable section

namespace NavierStokes.BoundaryDirection

open Domain Linear Linear.Boundary.Entry NormalWave

variable {d : ℕ} {D : Domain d} {T : D.TubeWidth} {G : SpaceTime d → Point d}
  {x : Point d} {t B L : ℝ} {k : ℕ}

theorem space_jets (h : ContDiff ℝ ∞ G) (hb : JetBound k G (t,x) B) :
    JetBound k (sectionAt G t) x B := by
  let L := ContinuousLinearMap.inr ℝ ℝ (Point d)
  have hL : ‖L‖ ≤ 1 := L.opNorm_le_bound zero_le_one fun y => by simp [L,Prod.norm_def]
  let g := fun z : SpaceTime d => G ((t,(0:Point d)) + z)
  have hg : ContDiff ℝ ∞ g := h.comp (contDiff_const.add contDiff_id)
  have he : sectionAt G t = g ∘ L := by funext y; simp [L,g,sectionAt]
  rw [he]
  refine jet_linear L hL hg ?_
  intro j hj
  unfold g
  rw [iteratedFDeriv_comp_add_left]
  simpa [L] using hb _ hj

theorem mixed_jets (h : ContDiff ℝ ∞ G) (hb : ∀ x, JetBound k G (t,x) B) :
    SpaceTimeBound k (sectionAt G) t B := by
  intro j n hj x
  induction j generalizing G k with
  | zero =>
    simp only [iteratedDeriv_zero]
    exact space_jets h (hb x) n (by omega)
  | succ j ih =>
    cases k with
    | zero => omega
    | succ k =>
      let F := fun p => fderiv ℝ G p (1,0)
      have he (y : Point d) : deriv (fun s => sectionAt G s y) =
          fun s => sectionAt F s y := funext fun s =>
        (ReturnMotion.time_partial (G := sectionAt G) (h.differentiable (by simp) (s,y))).deriv
      simp_rw [iteratedDeriv_succ',he]
      exact ih (G := F) (k := k) ((h.fderiv_right (by simp)).clm_apply contDiff_const)
        (fun y => jet_part h.contDiffAt (by simp [Prod.norm_def]) (hb y)) (by omega)

theorem spatial_jets (D : Domain d) (h : ContDiff ℝ ∞ G)
    (hb : ∀ x ∈ closure D.carrier, JetBound k G (t,x) B) :
    D.spatialBound k (sectionAt G t) B := by
  intro j hj x hx
  rw [iteratedFDerivWithin_eq_iteratedFDeriv D.uniqueDiffOn_closure
    ((section_smooth h t).contDiffAt.of_le (by simp)) hx]
  exact space_jets h (hb x hx) j hj

variable {z : Point d} {Γ : Set (Point d)} [Fintype (Index D z)] {S : Patch T z Γ}
  {a b ε : ℝ} {W : Window a b}

namespace Family

variable (H : Family S W G k B ε) (Y : Pair d)

def slow : Pair d where
  U := Y.U + sectionAt H.correction
  p := Y.p
  smooth := Y.smooth.add H.correction_smooth
  pressure := Y.pressure

theorem slow_solenoidal (he : Y.ExactAt D t) : D.SmoothSolenoidal ((H.slow Y).U t) :=
  (SmoothSolenoidal.of_piola (D := D) (Y.slice t).contDiffOn fun _ hx => (he _ hx).1).add
    (SmoothSolenoidal.of_piola (section_smooth H.correction_smooth t).contDiffOn
      fun x _ => H.correction_div t x)

theorem slow_off (ht : t ∉ W.span) : (H.slow Y).SameNear Y t := by
  filter_upwards [(isClosed_Icc (a := W.s-W.left) (b := W.l+W.right)).isOpen_compl.eventually_mem ht]
    with s hs
  refine ⟨?_,rfl⟩
  funext x
  exact (add_eq_left.mpr (H.correction_off hs x))

theorem residual (he : Y.ExactAt D t) (hY : D.spatialBound 2 (Y.U t) L)
    {r : ℝ} (hr : SpaceTimeBound 2 (sectionAt H.correction) t r) (hx : x ∈ D.carrier) :
    ‖D.pointNS (H.slow Y).U (H.slow Y).p t x‖ ≤ r + d*r + L*r + r*L + r*r := by
  have h := pointNS_add_bound (U := Y.U) (W := sectionAt H.correction)
    Y.smooth.contDiffOn H.correction_smooth Y.p hY hr hx
  rw [(he _ hx).2,sub_zero] at h
  exact h

end Family
end NavierStokes.BoundaryDirection
