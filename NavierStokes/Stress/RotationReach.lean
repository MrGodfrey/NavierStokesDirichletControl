module

public import NavierStokes.Stress.RotationInsert
import Mathlib.Tactic.Ring

@[expose] public section

namespace NavierStokes.Stress.Rotation

noncomputable section

open Set Smooth Filter Topology
open scoped ContDiff RealInnerProductSpace Distributions

open Domain Line

open External External.Rigid MeasureTheory BoxVolume

variable {D : Domain 3} {I K : Set ℝ} {Q : Set (Point 3)} {f : Fin 3 → Smooth (SpaceTime 3)}

open Osc Strong

variable {a b τ η : ℝ} {x y : D.VGraph}
    {N : D.VGraph →L[ℝ] D.Velocity →L[ℝ] D.Velocity}

theorem reach_cancelled
    (hn : Relative (V := D.VGraph) (H := D.Velocity) D.VEmbed N) (ha : Advects D N)
    (hQ : Q ⊆ D.carrier) (A : D.VectorArc N Q a τ b x)
    (hw : Cancelled D (Ioo A.start b) Q (components A.smooth))
    (hη : 0 < η) : Reach D N Q 2 a b x (A.w b) η := by
  obtain ⟨U,p,hu,hp,h⟩ := A.classical (Or.inr rfl) hn ha
  have hab := A.early.2.trans A.ordered
  have hf := components_inside A.smooth A.compact A.support
  obtain ⟨ι,hι,W,pc,hc,hz⟩ := hw
  obtain ⟨g,hg,u,e,l,hs',he⟩ := reach_of_waves (U := U) hn ha hab hη (layerSolver D hab) hQ
    (h _ (left_mem_Icc.mpr hab.le)).1 (h _ (right_mem_Icc.mpr hab.le)).1 hu hp
    (fun t ht z hz => ((h t ht).2.2 z hz).1) (fun t ht z hz => (h t ht).2.1 z hz)
    hf (fun t ht z hz => ((h t (Ioo_subset_Icc_self ht)).2.2 z hz).2) W hc hz
  have he₀ : Pressure.bodySlice D (singleForce_smooth 2 g).continuous =ᵐ[timeMeasure a A.start] 0 :=
    bodySlice_zero (singleForce_smooth 2 g).continuous (fun t ht z =>
      image_eq_zero_of_notMem_tsupport (fun h' => (not_lt.mpr ht.2.le)
        (hg.2 (singleForce_support 2 g h')).1.1))
  have h₁ := (A.free.replace_force he₀.symm).append hs' A.early.1.le hab.le
  refine ⟨g,⟨hg.1,Subset.trans hg.2 (prod_mono (Ioo_subset_Ioo A.early.1.le le_rfl)
    Subset.rfl)⟩,_,_,_,h₁,?_⟩
  rwa [joinPath_right hab]

theorem reach_target {z : D.VGraph} (h : Reach D N Q 2 a b x z (η/2))
    (hz : ‖z-y‖ < η/2) : Reach D N Q 2 a b x y η := by
  obtain ⟨g,hg,u,e,l,hu,he⟩ := h
  refine ⟨g,hg,u,e,l,hu,?_⟩
  rw [← sub_add_sub_cancel (u b) z y]
  exact (norm_add_le _ _).trans_lt ((add_lt_add he hz).trans_eq (add_halves η))

theorem vertical_reduction
    (hn : Relative (V := D.VGraph) (H := D.Velocity) D.VEmbed N) (ha : Advects D N)
    {l r : Fin 3 → ℝ} (hl : ∀ i, l i < r i) (hQ : D.IsInteriorControl (region l r))
    (A : D.VectorArc N (region l r) a τ b x)
    (hw : Balanced D (components A.smooth))
    (hη : 0 < η) : Reach D N (region l r) 2 a b x (A.w b) η := by
  obtain ⟨B,hB,he⟩ := insert_stress hn ha hl hQ A hw (half_pos hη)
  exact reach_target (reach_cancelled hn ha hQ.2.2 B hB (half_pos hη)) he

theorem balanced_trivial (h : tangent D = ⊥) (f : Fin 3 → Smooth (SpaceTime 3)) :
    Balanced D f := by
  intro t p hp
  have hzero : p = 0 := by
    have hm : p ∈ tangent D := hp
    rwa [h,Submodule.mem_bot] at hm
  rw [hzero,map_zero]


/-- In the symmetric case the first stage must preserve a smooth trajectory
with a free interval at each end. Its two free margins need not be uniform. -/
def SpinReduction (D : Domain 3) (N : D.VGraph →L[ℝ] D.Velocity →L[ℝ] D.Velocity)
    (Q : Set (Point 3)) : Prop :=
  ∀ {a τ b : ℝ} {x : D.VGraph}, ∀ A : D.VectorArc N Q a τ b x, ∀ η : ℝ, 0 < η →
    ∃ B : D.VectorArc N Q a τ b x, Balanced D (components B.smooth) ∧ ‖B.w b - A.w b‖ < η

theorem spin_trivial (h : tangent D = ⊥) : SpinReduction D N Q := by
  intro a τ b x A η hη
  exact ⟨A,balanced_trivial h _,by simpa using hη⟩

theorem vertical_reach
    (hn : Relative (V := D.VGraph) (H := D.Velocity) D.VEmbed N) (ha : Advects D N)
    {l r : Fin 3 → ℝ} (hl : ∀ i, l i < r i) (hQ : D.IsInteriorControl (region l r))
    (h : D.ShortDrive N (region l r)) (hs : SpinReduction D N (region l r))
    (hab : a < b) (x y : D.VGraph) (hη : 0 < η) : Reach D N (region l r) 2 a b x y η := by
  obtain ⟨τ,h₁,h₂⟩ := exists_between hab
  obtain ⟨A,hA⟩ := h.vector_arc hn x y h₁ h₂ (half_pos hη)
  obtain ⟨B,hB,hb⟩ := hs A _ (half_pos (half_pos hη))
  exact reach_target (reach_target (vertical_reduction hn ha hl hQ B hB (half_pos (half_pos hη)))
    hb) hA

theorem vertical_entry (hQ : D.IsInteriorControl Q) (h : Drives D (Or.inr rfl))
    (hs : ∀ N : D.VGraph →L[ℝ] D.Velocity →L[ℝ] D.Velocity,
      Relative (V := D.VGraph) (H := D.Velocity) D.VEmbed N → Advects D N →
      ∀ B, D.IsInteriorControl B → SpinReduction D N B)
    (hab : a < b) {v : D.Path} {z : D.Velocity} (hx : z ∈ D.V) (hv : v b ∈ D.V) :
    Iteration.InteriorEntry Q (axis 2) z v a b := by
  obtain ⟨N,hn,hr,ha⟩ := (stokesH2 D).physical_exists (Or.inr rfl)
  obtain ⟨l,r,hl,hB,hsub⟩ := inner_box hQ
  exact entry_of_reach hr hab (fun X Y _ hη =>
    (vertical_reach hn ha hl hB (h N hn hr ha _ hB) (hs N hn ha _ hB) hab X Y hη).enlarge hsub)
      hx hv

theorem asymmetric_entry (hQ : D.IsInteriorControl Q) (h : Drives D (Or.inr rfl))
    (ht : tangent D = ⊥) (hab : a < b)
    {v : D.Path} {z : D.Velocity} (hx : z ∈ D.V) (hv : v b ∈ D.V) :
    Iteration.InteriorEntry Q (axis 2) z v a b :=
  vertical_entry hQ h (fun _ _ _ _ _ => spin_trivial ht) hab hx hv

end
end NavierStokes.Stress.Rotation
