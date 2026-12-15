module

public import NavierStokes.Potential.BoundaryCompletion
public import NavierStokes.Potential.SynthesisTime
public import Mathlib.Analysis.Calculus.Deriv.Prod

/-! # Smooth curves of tangential jets on the wall -/

@[expose] public section

open Set Filter Topology Metric MeasureTheory
open scoped ContDiff BoundedContinuousFunction

noncomputable section

namespace NavierStokes.Domain

variable {d : ℕ} {D : Domain d} {F : ℝ → Point d → ℝ}

def ScalarFamily (D : Domain d) (F : ℝ → Point d → ℝ) : Prop :=
  ContDiffOn ℝ ∞ (Function.uncurry F) (univ ×ˢ closure D.carrier)

def familyTimeDiff (D : Domain d) (F : ℝ → Point d → ℝ) (t : ℝ) (x : Point d) : ℝ :=
  fderivWithin ℝ (Function.uncurry F) (univ ×ˢ closure D.carrier) (t,x) (1,0)

namespace ScalarFamily

theorem smooth (h : D.ScalarFamily F) :
    ContDiffOn ℝ ∞ (Function.uncurry F) (univ ×ˢ closure D.carrier) := h

theorem spatial (h : D.ScalarFamily F) (t : ℝ) :
    ContDiffOn ℝ ∞ (F t) (closure D.carrier) :=
  h.smooth.comp (contDiffOn_const (c := t) |>.prodMk contDiffOn_id) (fun _ hx => ⟨mem_univ _,hx⟩)

theorem dt (h : D.ScalarFamily F) : D.ScalarFamily (D.familyTimeDiff F) :=
  (h.smooth.fderivWithin (uniqueDiffOn_univ.prod D.uniqueDiffOn_closure)
    (by simp : ∞ + 1 ≤ ∞)).clm_apply contDiffOn_const

theorem hasDerivAt (h : D.ScalarFamily F) {x : Point d} (hx : x ∈ closure D.carrier) (t : ℝ) :
    HasDerivAt (fun s => F s x) (D.familyTimeDiff F t x) t :=
  (h.smooth.differentiableOn (by simp) (t,x) ⟨mem_univ _,hx⟩).hasFDerivWithinAt.comp_hasDerivAt
    t (f := fun s => (s,x)) (f' := (1,0)) ((hasDerivAt_id' t).prodMk (hasDerivAt_const t x))
    (Eventually.of_forall fun _ => ⟨mem_univ _,hx⟩)

theorem diff (h : D.ScalarFamily F) (i : Fin d) :
    D.ScalarFamily (fun t => D.wallDiff i (F t)) := by
  have hu := (uniqueDiffOn_univ (𝕜 := ℝ) (E := ℝ)).prod D.uniqueDiffOn_closure
  have hs := (h.smooth.fderivWithin hu (by simp : ∞ + 1 ≤ ∞)).clm_apply
    ((contDiffOn_const (c := (0 : ℝ))).prodMk
      ((D.wallAxis_smooth i).contDiffOn.comp contDiffOn_snd (fun _ hx => hx.2)))
  apply hs.congr
  rintro ⟨t,x⟩ hx
  have hd : HasFDerivAt (fun y : Point d => (t,y))
      (ContinuousLinearMap.inr ℝ ℝ (Point d)) x :=
    (hasFDerivAt_const t x).prodMk (hasFDerivAt_id (𝕜 := ℝ) (x := x))
  have he := ((h.smooth.differentiableOn (by simp) (t,x) hx).hasFDerivWithinAt.comp x
    hd.hasFDerivWithinAt (s := closure D.carrier) (fun _ hy => ⟨hx.1,hy⟩)).fderivWithin
      (D.uniqueDiffOn_closure x hx.2)
  change fderivWithin ℝ (F t) (closure D.carrier) x = _ at he
  change D.wallDiff i (F t) x = _
  rw [wallDiff,he]
  rfl

theorem word (h : D.ScalarFamily F) (l : List (Fin d)) :
    D.ScalarFamily (fun t => D.wallWord l (F t)) := by
  induction l generalizing F with
  | nil => exact h
  | cons i l ih => exact ih (h.diff i)

def slice (h : D.ScalarFamily F) (t : ℝ) : ↥(frontier D.carrier) →ᵇ ℝ := by
  have : CompactSpace (frontier D.carrier) := isCompact_iff_compactSpace.mp D.compact_boundary
  exact BoundedContinuousFunction.mkOfCompact ⟨fun x => F t x.val,
    ((h.spatial t).continuousOn.mono frontier_subset_closure).domRestrict⟩

theorem slice_continuous (h : D.ScalarFamily F) : Continuous h.slice := by
  apply continuous_iff_continuousAt.mpr
  intro t
  have hu := ((isCompact_closedBall t (1 : ℝ)).prod D.compact_closure).uniformContinuousOn_of_continuous
    (h.smooth.continuousOn.mono (prod_mono (subset_univ _) (Subset.refl _)))
  apply Metric.continuousAt_iff.mpr
  intro ε hε
  obtain ⟨δ,hδ,hd⟩ := Metric.uniformContinuousOn_iff.mp hu (ε/2) (half_pos hε)
  refine ⟨min 1 δ,lt_min one_pos hδ,?_⟩
  intro s hs
  have hs' := lt_min_iff.mp hs
  refine lt_of_le_of_lt ((BoundedContinuousFunction.dist_le (half_pos hε).le).mpr ?_)
    (half_lt_self hε)
  intro x
  have hx := frontier_subset_closure x.property
  exact (hd (s,x.val) ⟨mem_closedBall.mpr hs'.1.le,hx⟩ (t,x.val)
    ⟨mem_closedBall_self zero_le_one,hx⟩ (by simpa [Prod.dist_eq] using hs'.2)).le

theorem slice_hasDerivAt (h : D.ScalarFamily F) (t : ℝ) :
    HasDerivAt h.slice (h.dt.slice t) t := by
  have hc := h.dt.slice_continuous
  have he : (fun s => (∫ r in (0:ℝ)..s, h.dt.slice r) + h.slice 0) = h.slice := by
    funext s
    ext x
    let L : (↥(frontier D.carrier) →ᵇ ℝ) →L[ℝ] ℝ := BoundedContinuousFunction.evalCLM ℝ x
    change L ((∫ r in (0:ℝ)..s, h.dt.slice r) + h.slice 0) = L (h.slice s)
    rw [map_add,← L.intervalIntegral_comp_comm (hc.intervalIntegrable 0 s)]
    exact (eq_sub_iff_add_eq.mp (intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun r => L (h.slice r)) (f' := fun r => L (h.dt.slice r))
      (fun r _ => h.hasDerivAt (frontier_subset_closure x.property) r)
      ((L.continuous.comp hc).intervalIntegrable 0 s)))
  have hd := (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).add_const (h.slice 0)
  rw [he] at hd
  exact hd

theorem slice_smooth (h : D.ScalarFamily F) : ContDiff ℝ ∞ h.slice := by
  rw [contDiff_infty]
  intro n
  induction n generalizing F with
  | zero => simpa using h.slice_continuous
  | succ n ih =>
    have he : deriv h.slice = h.dt.slice := funext fun t => (h.slice_hasDerivAt t).deriv
    rw [Nat.cast_succ,contDiff_succ_iff_deriv,he]
    exact ⟨fun t => (h.slice_hasDerivAt t).differentiableAt,by simp,ih h.dt⟩

theorem jets_smooth (h : D.ScalarFamily F) (k : ℕ) :
    ContDiff ℝ ∞ (fun t => D.wallJets k (F t)) := by
  apply contDiff_pi.mpr
  intro l
  have he : (fun t => D.wallJets k (F t) l) = (h.word l.val).slice := by
    funext t
    ext x
    exact wallJets_apply (h.spatial t) k l x
  rw [he]
  exact (h.word l.val).slice_smooth

end ScalarFamily
end NavierStokes.Domain
