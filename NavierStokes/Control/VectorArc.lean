module

public import NavierStokes.Control.FixedDrive
public import NavierStokes.Equations.Forcing
import Mathlib.Tactic.Linarith

/-!
# Strong vector control from arbitrary form data

The construction keeps a positive free interval before the control
and continues freely past the specified terminal time. Thus the entire
controlled window, including both ends, lies inside a strong interval.
-/

@[expose] public section

open Set MeasureTheory Filter
open scoped ContDiff RealInnerProductSpace Topology

noncomputable section

namespace NavierStokes.Domain

open Pressure

variable {d : ℕ} {D : Domain d} {N : D.VGraph →L[ℝ] D.Velocity →L[ℝ] D.Velocity}
    {Q : Set (Point d)} {a b T : ℝ} {x y z : D.VGraph}

variable {τ η : ℝ} {hd : d = 2 ∨ d = 3}

/-- The tails are actual strong continuations, so they may be used
for regularity in a neighbourhood of the endpoints. -/
structure VectorArc (D : Domain d) (N : D.VGraph →L[ℝ] D.Velocity →L[ℝ] D.Velocity)
    (Q : Set (Point d)) (a τ b : ℝ) (x : D.VGraph) where
  start : ℝ
  stop : ℝ
  early : start ∈ Ioo a τ
  ordered : τ < b
  late : b < stop
  F : Force d
  smooth : ContDiff ℝ ∞ F
  compact : HasCompactSupport F
  support : tsupport F ⊆ Ioo start b ×ˢ Q
  w : ℝ → D.VGraph
  r : D.Path
  g : D.Path
  strong : Strong.Solution (V := D.VGraph) (H := D.Velocity)
    D.VEmbed N a stop x (bodySlice D smooth.continuous) w r g

theorem ShortDrive.vector_arc (h : D.ShortDrive N Q)
    (hn : Strong.Relative (V := D.VGraph) (H := D.Velocity) D.VEmbed N)
    (x y : D.VGraph) (ha : a < τ) (hb : τ < b) (hη : 0 < η) :
    ∃ A : D.VectorArc N Q a τ b x, ‖A.w b-y‖ < η := by
  obtain ⟨t,ht,u,v,p,hu⟩ := hn.free_next D.VEmbed_isCompactOperator D.VEmbed_injective a x
  obtain ⟨s,hs,hs'⟩ := exists_between (lt_min ha ht)
  obtain ⟨hsτ,hst⟩ := lt_min_iff.mp hs'
  have h₀ := ((Remainder.Evolution.of_solution hu).restrict le_rfl hs.le hst.le).to_solution
  rw [hu.initial] at h₀
  have hx : D.Prepared N (u s) := ⟨a,s,hs,x,u,v,p,h₀,rfl⟩
  have hsb := hsτ.trans hb
  obtain ⟨F,hf,hc,hq,w,r,g,hw,he⟩ := h.prescribed hn hx y hsb hη
  have he₀ : bodySlice D hf.continuous =ᵐ[timeMeasure a s] 0 :=
    bodySlice_zero hf.continuous (fun t ht x => image_eq_zero_of_notMem_tsupport
      (fun h' => (not_lt.mpr ht.2.le) (hq h').1.1))
  have h₁ := (h₀.replace_force he₀.symm).append hw hs.le hsb.le
  obtain ⟨c,hc',W,R,G,hW⟩ := hn.free_next D.VEmbed_isCompactOperator D.VEmbed_injective b
    (joinPath s u w b)
  have he₁ : bodySlice D hf.continuous =ᵐ[timeMeasure b c] 0 :=
    bodySlice_zero hf.continuous (fun t ht x => image_eq_zero_of_notMem_tsupport
      (fun h' => (not_lt.mpr ht.1.le) (hq h').1.2))
  have h₂ := h₁.append (hW.replace_force he₁.symm) (hs.trans hsb).le hc'.le
  refine ⟨⟨s,c,⟨hs,hsτ⟩,hb,hc',F,hf,hc,hq,_,_,_,h₂⟩,?_⟩
  change ‖joinPath b (joinPath s u w) W b-y‖ < η
  rwa [joinPath_left le_rfl,joinPath_right hsb]

namespace VectorArc

variable (A : D.VectorArc N Q a τ b x)

theorem solution : Strong.Solution (V := D.VGraph) (H := D.Velocity)
    D.VEmbed N a b x (bodySlice D A.smooth.continuous) A.w A.r A.g := by
  have hab := A.early.1.trans (A.early.2.trans A.ordered)
  have h := ((Remainder.Evolution.of_solution A.strong).restrict le_rfl hab.le A.late.le).to_solution
  rwa [A.strong.initial] at h

theorem free : Strong.Solution (V := D.VGraph) (H := D.Velocity)
    D.VEmbed N a A.start x 0 A.w A.r A.g := by
  have hs := A.early.2.trans A.ordered
  have h := ((Remainder.Evolution.of_solution A.solution).restrict le_rfl A.early.1.le hs.le).to_solution
  rw [A.strong.initial] at h
  exact h.replace_force (bodySlice_zero A.smooth.continuous fun t ht z =>
    image_eq_zero_of_notMem_tsupport fun h' => (not_lt.mpr ht.2.le) (A.support h').1.1)

theorem leray (hr : Strong.Realizes D hd N) :
    D.LerayHopf (D.VEmbed x) A.F (D.VEmbed ∘ A.w) a b :=
  A.solution.leray hr (A.early.1.trans (A.early.2.trans A.ordered))

theorem free_leray (hr : Strong.Realizes D hd N) :
    D.LerayHopf (D.VEmbed x) 0 (D.VEmbed ∘ A.w) a A.start := by
  have hu := A.free.replace_force
    (bodySlice_zero (show Continuous (0 : Force d) from continuous_zero) (fun _ _ _ => rfl)).symm
  exact hu.leray hr A.early.1

end VectorArc

end NavierStokes.Domain
