module

public import NavierStokes.BoundaryEntry.Uniform
public import NavierStokes.BoundaryEntry.Blend
import Mathlib.Tactic.Linarith

/-! # Short smooth free arcs at the two ends -/

@[expose] public section

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section

namespace NavierStokes.Linear.Boundary.Entry

open Domain Pressure Remainder Strong

variable {d : ℕ} [NeZero d] {D : Domain d} {a b c s t l r η : ℝ}
    {v : ℝ → D.VGraph} {P : Pair d} {x y : D.VGraph}
    {N : D.VGraph →L[ℝ] D.Velocity →L[ℝ] D.Velocity}

structure Reference (D : Domain d) (a b : ℝ) (v : ℝ → D.VGraph) (P : Pair d) : Prop where
  ordered : a < b
  models : ∀ t ∈ Icc a b, P.Models D (D.VEmbed ∘ v) t
  wall : ∀ t ∈ Icc a b, ∀ x ∈ frontier D.carrier, P.U t x = 0
  regular : ∃ K : ℝ, Track D a b (D.VEmbed ∘ v) K K ∧ ∀ r : ℝ, 0 < r →
    ∀ᶠ s in 𝓝 a, s ∈ Icc a b → Track D a s (D.VEmbed ∘ v) K r

theorem reference (hd : d = 2 ∨ d = 3)
    (hn : Relative (V := D.VGraph) (H := D.Velocity) D.massInclusion N)
    (ha : Advects D N) {e g : D.Path}
    (h : Strong.Solution D.massInclusion N a b x 0 v e g)
    (hs : a < s) (hst : s < t) (ht : t < b) :
    ∃ P : Pair d, Reference D s t v P := by
  have h₀ : Continuous (0 : NavierStokes.Force d) := continuous_zero
  have h' := h.replace_force (bodySlice_zero h₀ (fun _ _ _ => rfl)).symm
  obtain ⟨m,hm,hm'⟩ := exists_between hs
  let A : D.VectorArc N ∅ a s t x :=
    ⟨m,b,⟨hm,hm'⟩,hst,ht,0,contDiff_const,HasCompactSupport.zero,
      by simp,v,e,g,h'⟩
  obtain ⟨U,p,hU,hp,he⟩ := A.classical hd hn ha
  refine ⟨⟨U,p,hU,hp⟩,hst,fun y hy => ?_,fun y hy => (he y ⟨hm'.le.trans hy.1,hy.2⟩).2.1,?_⟩
  · have hh := he y ⟨hm'.le.trans hy.1,hy.2⟩
    exact ⟨hh.2.2,hh.1⟩
  exact tracks ((Evolution.of_solution h).restrict hs.le hst.le ht.le).to_solution hst.le

theorem initial_reference (hd : d = 2 ∨ d = 3)
    (hn : Relative (V := D.VGraph) (H := D.Velocity) D.massInclusion N)
    (ha : Advects D N) (hr : Realizes D hd N) (hab : a < b) (x : D.VGraph) :
    ∃ s t : ℝ, a < s ∧ t < b ∧ ∃ v : ℝ → D.VGraph, ∃ P : Pair d,
      Reference D s t v P ∧ ∀ c ∈ Icc s t,
        D.LerayHopf (D.VEmbed x) 0 (D.VEmbed ∘ v) a c := by
  obtain ⟨T,hT,v,e,g,h⟩ := hn.free_next D.massInclusion_compact D.massInclusion_injective a x
  obtain ⟨t,ht,hu⟩ := exists_between (lt_min hT hab)
  obtain ⟨s,hs,hst⟩ := exists_between ht
  obtain ⟨hu',ht'⟩ := lt_min_iff.mp hu
  obtain ⟨P,hP⟩ := reference hd hn ha h hs hst hu'
  refine ⟨s,t,hs,ht',v,P,hP,fun c hc => ?_⟩
  have h₀ := hs.trans_le hc.1
  have h₁ := ((Evolution.of_solution h).restrict le_rfl h₀.le (hc.2.trans hu'.le)).to_solution
  rw [h.initial] at h₁
  have h₂ := h₁.replace_force
    (bodySlice_zero (show Continuous (0 : NavierStokes.Force d) from continuous_zero)
      (fun _ _ _ => rfl)).symm
  exact h₂.leray hr h₀

theorem final_reference (hd : d = 2 ∨ d = 3)
    (hn : Relative (V := D.VGraph) (H := D.Velocity) D.massInclusion N)
    (ha : Advects D N) (hab : a < b) (y : D.VGraph) (hη : 0 < η) :
    ∃ s t : ℝ, a < s ∧ s < b ∧ b < t ∧ ∃ v : ℝ → D.VGraph, ∃ P : Pair d,
      Reference D s t v P ∧ ‖v b - y‖ < η := by
  obtain ⟨T,hT,v,e,g,h⟩ := hn.free_next D.massInclusion_compact D.massInclusion_injective 0 y
  obtain ⟨δ,hδ,hh⟩ := Metric.continuousWithinAt_iff.mp
    (h.continuous 0 (left_mem_Icc.mpr hT.le)) η hη
  obtain ⟨r,hr,hl⟩ := exists_between (lt_min hδ (lt_min hT (sub_pos.mpr hab)))
  obtain ⟨hrδ,h'⟩ := lt_min_iff.mp hl
  obtain ⟨hrT,hrb⟩ := lt_min_iff.mp h'
  have he := hh (show r ∈ Icc 0 T from ⟨hr.le,hrT.le⟩)
    (by rw [Real.dist_eq,sub_zero,abs_of_pos hr]; exact hrδ)
  rw [dist_eq_norm,h.initial] at he
  obtain ⟨s,hs,hs'⟩ := exists_between (show b-r < b by linarith)
  obtain ⟨t,ht,ht'⟩ := exists_between (show b < T+(b-r) by linarith)
  have h₀ := h.translate (b-r)
  rw [zero_add] at h₀
  obtain ⟨P,hP⟩ := reference hd hn ha h₀ hs (hs'.trans ht) ht'
  exact ⟨s,t,by linarith,hs',ht,_,P,hP,by rw [sub_sub_cancel];exact he⟩

end NavierStokes.Linear.Boundary.Entry
