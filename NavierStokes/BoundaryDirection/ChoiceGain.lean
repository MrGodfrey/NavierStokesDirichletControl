module

public import NavierStokes.BoundaryDirection.ChoiceStep
public import NavierStokes.BoundaryDirection.ChoiceShift
public import NavierStokes.BoundaryDirection.Reference
public import NavierStokes.BoundaryDirection.WallEquation
public import NavierStokes.BoundaryEntry.Transfer
public import NavierStokes.Layers.InnerConstruction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # From uniform oscillatory fields to the full boundary iteration

At the level of regular windows the reference velocity is classical.
The entry construction uses only a short, strictly interior interval
on which the enlarged-domain solution has a smooth margin. -/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ContDiff RealInnerProductSpace
noncomputable section

namespace NavierStokes.Linear.Boundary

open Domain Strong

variable {d : ℕ} {D : Domain d} {G : Background d} {a b t s h δ K R S M : ℝ}
open Iteration BoundaryDirection Entry
variable {Γ Γ₀ : Set (Point d)} {v : D.Path} {z : Point d} {T : D.TubeWidth}
  [Fintype (Index D z)] {P : Patch T z Γ₀}

theorem WaveSupply.rule [NeZero d] (hP : WaveSupply P s t)
    (hd : d=2 ∨ d=3) (hΓ : Γ₀ ⊆ Γ)
    {b : ℝ} (hw : RegularWindow D v s t b) (hs : s < t) :
    ∃ p C : ℕ → ℝ, (∀ m, 0 < p m) ∧
      GainRule (translated v s) (tsupport P.χ) (t-s) p C (wallEquation D Γ) := by
  obtain ⟨G,q,hq,hG,hwall,he,hv⟩ := reference hw hs
  apply steps_rule
  intro m
  obtain ⟨p,X,hp,hX,h⟩ := hP.step hd hG m
  refine ⟨p,X,hp,hX,?_⟩
  intro a l r ha hb hl hr hg x hx
  obtain ⟨Y⟩ := h a l r ha hb hl hr hg x hx
  have hi := Icc_subset_Icc ha hb
  have hy := Y.wallEquation hd hl.1 (fun u hu => hG u (hi hu))
    (fun u hu => hwall u (hi hu)) hq (fun u hu => he u (hi hu))
    (fun u hu => hv u (hi hu)) (P.subset.trans hΓ)
  exact Y.deliver hy (mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos hr.1 _))

theorem normal_gain [NeZero d] (hP : ∀ s t, WaveSupply P s t)
    (hd : d=2 ∨ d=3) (hΓ : Γ₀ ⊆ Γ) : D.NormalGain Γ Γ₀ := by
  intro s t b _ hs _ v hw
  obtain ⟨p,C,hp,h⟩ := (hP s t).rule hd hΓ hw hs
  exact ⟨_,p,C,P.bounded,P.subset,hp,h⟩

theorem normal_prepared [NeZero d] (hP : ∀ s t, WaveSupply P s t)
    (hd : d=2 ∨ d=3) (hΓ : Γ₀ ⊆ Γ)
    (hM : MarginTransfer D Γ Γ₀ P.inner) : D.BoundaryFromV Γ Γ₀ := by
  refine (normal_gain hP hd hΓ).prepared hd ?_
  intro a b c t _ hab hbc _ x hx v _ _ hw
  exact hM.normal_entry hd (fun F => F.buildsLayers) P.open_wall hab
    (D.closure_V_subset_H (subset_closure hx)) (hw.values _ (left_mem_Icc.mpr hbc.le))

end NavierStokes.Linear.Boundary
