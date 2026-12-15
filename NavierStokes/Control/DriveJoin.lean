module

public import NavierStokes.Control.StrongShift
public import NavierStokes.Equations.ShiftWeak
import Mathlib.Tactic.Linarith

/-!
# Concatenating strongly controlled vector trajectories

The sum of the original force and the time-translated second force
is smooth everywhere, including the common endpoint.
-/

@[expose] public section

open Set MeasureTheory Filter
open scoped ContDiff RealInnerProductSpace Topology

noncomputable section

namespace NavierStokes.Domain

open Pressure

variable {d : ℕ} {D : Domain d} {N : D.VGraph →L[ℝ] D.Velocity →L[ℝ] D.Velocity}
    {Q : Set (Point d)} {a b T : ℝ} {x y z : D.VGraph}

theorem bodySlice_congr {F G : Force d} (hf : Continuous F) (hg : Continuous G)
    (h : ∀ t ∈ Ioo a b, ∀ x, F (t,x) = G (t,x)) :
    bodySlice D hf =ᵐ[timeMeasure a b] bodySlice D hg := by
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  apply Lp.ext
  filter_upwards [bodySlice_ae D hf t,bodySlice_ae D hg t] with x hx hy
  exact hx.trans ((h t ht x).trans hy.symm)

theorem bodySlice_zero {F : Force d} (hf : Continuous F)
    (h : ∀ t ∈ Ioo a b, ∀ x, F (t,x) = 0) :
    bodySlice D hf =ᵐ[timeMeasure a b] 0 := by
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  apply Lp.ext
  filter_upwards [bodySlice_ae D hf t,Lp.coeFn_zero (Point d) 2 D.bulk] with x hx hy
  exact hx.trans ((h t ht x).trans hy.symm)

theorem Drive.translate (h : D.Drive N Q T x y) (a : ℝ) :
    ∃ F : Force d, ∃ hf : ContDiff ℝ ∞ F,
      HasCompactSupport F ∧ tsupport F ⊆ Ioo a (a+T) ×ˢ Q ∧
        ∃ w r g, Strong.Solution (V := D.VGraph) (H := D.Velocity)
          D.VEmbed N a (a+T) x (bodySlice D hf.continuous) w r g ∧ w (a+T) = y := by
  obtain ⟨F,hf,hc,hs,w,r,g,hw,he⟩ := h
  have h' : ContDiff ℝ ∞ (shiftField a F) :=
    hf.comp ((contDiff_fst.sub contDiff_const).prodMk contDiff_snd)
  have heq : shiftField a F = F ∘ Homeomorph.subRight ((a,0) : SpaceTime d) := by
    funext z
    change F (z.1-a,z.2) = F (z.1-a,z.2-0)
    rw [sub_zero]
  have hu := hw.translate a
  rw [zero_add,add_comm T] at hu
  refine ⟨_,h',?_,?_,_,_,_,hu,?_⟩
  · rw [heq]
    exact hc.comp_homeomorph _
  · rw [heq,tsupport_comp_eq_preimage]
    intro z hz
    have ht : z.1-a ∈ Ioo 0 T ∧ z.2-0 ∈ Q := hs hz
    rw [TimeShift.mem_Ioo,zero_add,add_comm T,sub_zero] at ht
    exact ht
  · change w (a+T-a) = y
    rwa [add_sub_cancel_left]

theorem drive_composes (D : Domain d) (N : D.VGraph →L[ℝ] D.Velocity →L[ℝ] D.Velocity)
    (Q : Set (Point d)) : Control.Composes (D.Drive N Q) := by
  intro s t hs ht x y z h₁ h₂
  obtain ⟨F,hf,hc,hf',w,r,g,hw,he⟩ := h₁
  obtain ⟨G,hg,hk,hg',u,v,p,hu,hz⟩ := h₂.translate s
  have hab : s < s+t := lt_add_of_pos_right _ ht
  have hL := hw.replace_force (bodySlice_congr hf.continuous (hf.add hg).continuous
    (fun a ha b => by
      have h0 : G (a,b) = 0 := image_eq_zero_of_notMem_tsupport
        (fun h => (not_lt.mpr ha.2.le) (hg' h).1.1)
      rw [h0,add_zero]))
  have hR := hu.replace_force (bodySlice_congr hg.continuous (hf.add hg).continuous
    (fun a ha b => by
      have h0 : F (a,b) = 0 := image_eq_zero_of_notMem_tsupport
        (fun h => (not_lt.mpr ha.1.le) (hf' h).1.2)
      rw [h0,zero_add]))
  rw [← he] at hR
  refine ⟨_,hf.add hg,hc.add hk,?_,_,_,_,hL.append hR hs.le hab.le,?_⟩
  · exact (tsupport_add F G).trans (union_subset
      (hf'.trans (prod_mono (Ioo_subset_Ioo le_rfl hab.le) Subset.rfl))
      (hg'.trans (prod_mono (Ioo_subset_Ioo hs.le le_rfl) Subset.rfl)))
  · exact (joinPath_right hab).trans hz

theorem drive_free {w : ℝ → D.VGraph} {r g : D.Path}
    (h : Strong.Solution (V := D.VGraph) (H := D.Velocity) D.VEmbed N 0 T x 0 w r g)
    (Q : Set (Point d)) : D.Drive N Q T x (w T) := by
  have hf : ContDiff ℝ ∞ (0 : Force d) := contDiff_const
  exact ⟨_,hf,HasCompactSupport.zero,by simp,_,_,_,h.replace_force
    (bodySlice_zero hf.continuous (fun _ _ _ => rfl)).symm,rfl⟩

end NavierStokes.Domain
