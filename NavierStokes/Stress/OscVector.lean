module

public import NavierStokes.Stress.OscDrive
public import NavierStokes.Control.VectorClassical
import Mathlib.Tactic.Ring

@[expose] public section

namespace NavierStokes.Stress.Osc

noncomputable section

open Set Smooth Filter Topology
open scoped ContDiff RealInnerProductSpace Distributions

open Domain Line

variable {d : ℕ} {D : Domain d} {I : Set ℝ} {Q : Set (Point d)} {j : Fin d}

open MeasureTheory Strong BoxVolume

variable [NeZero d] {a b τ η : ℝ} {x y : D.VGraph}
    {N : D.VGraph →L[ℝ] D.Velocity →L[ℝ] D.Velocity}

def components {F : Force d} (h : ContDiff ℝ ∞ F) (i : Fin d) : Smooth (SpaceTime d) :=
  ⟨fun z => F z i,contDiff_euclidean.mp h i⟩

omit [NeZero d] in
theorem components_inside {F : Force d} (h : ContDiff ℝ ∞ F) (hc : HasCompactSupport F)
    (hs : tsupport F ⊆ I ×ˢ Q) (i : Fin d) : Inside (I ×ˢ Q) (components h i) := by
  have hh : tsupport (components h i).val ⊆ tsupport F := by
    apply closure_mono
    intro z hz
    exact fun he => hz (by change F z i = 0;rw [he];rfl)
  exact ⟨hc.of_isClosed_subset (isClosed_tsupport _) hh,hh.trans hs⟩

def WaveSolver (D : Domain d) (I : Set ℝ) (Q : Set (Point d)) (j : Fin d) :=
  ∀ f : Fin d → Smooth (SpaceTime d), (∀ i, Inside (I ×ˢ Q) (f i)) →
    ∃ (ι : Type) (_ : Fintype ι) (W : ι → Wave D I Q j) (pc : Smooth (SpaceTime d)),
      Inside (I ×ˢ Q) pc ∧ ∀ i, i ≠ j → corrected f W pc i = 0

theorem planar_waves {P : Domain 2} {l r : Fin 2 → ℝ} (hl : ∀ i, l i < r i)
    (hQ : P.IsInteriorControl (region l r)) (a b : ℝ) :
    WaveSolver P (Ioo a b) (region l r) 0 := by
  intro f hf
  obtain ⟨W,p,hp,_,hz⟩ := momentfields hl isOpen_Ioo hQ hf
  refine ⟨Fin 4,inferInstance,W,p,hp,?_⟩
  intro i hi
  rwa [show i = 1 by omega]

theorem reach_of_vector (hd : d = 2 ∨ d = 3)
    (hn : Relative (V := D.VGraph) (H := D.Velocity) D.VEmbed N) (ha : Advects D N)
    (hQ : Q ⊆ D.carrier) (A : D.VectorArc N Q a τ b x)
    (hs : LayerSolver D A.start b) (hw : WaveSolver D (Ioo A.start b) Q j)
    (hη : 0 < η) : Reach D N Q j a b x (A.w b) η := by
  obtain ⟨U,p,hu,hp,h⟩ := A.classical hd hn ha
  have hab := A.early.2.trans A.ordered
  have hf := components_inside A.smooth A.compact A.support
  obtain ⟨ι,hι,W,pc,hc,hz⟩ := hw _ hf
  obtain ⟨g,hg,u,e,l,hs',he⟩ := reach_of_waves (U := U) hn ha hab hη hs hQ
    (h _ (left_mem_Icc.mpr hab.le)).1 (h _ (right_mem_Icc.mpr hab.le)).1 hu hp
    (fun t ht z hz => ((h t ht).2.2 z hz).1) (fun t ht z hz => (h t ht).2.1 z hz)
    hf (fun t ht z hz => ((h t (Ioo_subset_Icc_self ht)).2.2 z hz).2) W hc hz
  have he₀ : Pressure.bodySlice D (singleForce_smooth j g).continuous =ᵐ[timeMeasure a A.start] 0 :=
    bodySlice_zero (singleForce_smooth j g).continuous (fun t ht z =>
      image_eq_zero_of_notMem_tsupport (fun h' => (not_lt.mpr ht.2.le)
        (hg.2 (singleForce_support j g h')).1.1))
  have h₁ := (A.free.replace_force he₀.symm).append hs' A.early.1.le hab.le
  refine ⟨g,⟨hg.1,Subset.trans hg.2 (prod_mono (Ioo_subset_Ioo A.early.1.le le_rfl)
    Subset.rfl)⟩,_,_,_,h₁,?_⟩
  rwa [joinPath_right hab]


theorem reach_of_short (hd : d = 2 ∨ d = 3)
    (hn : Relative (V := D.VGraph) (H := D.Velocity) D.VEmbed N) (ha : Advects D N)
    (hQ : Q ⊆ D.carrier) (h : D.ShortDrive N Q)
    (hs : ∀ r, r < b → LayerSolver D r b)
    (hw : ∀ r, r < b → WaveSolver D (Ioo r b) Q j)
    (hab : a < b) (x y : D.VGraph) (hη : 0 < η) : Reach D N Q j a b x y η := by
  obtain ⟨τ,h₁,h₂⟩ := exists_between hab
  obtain ⟨A,hA⟩ := h.vector_arc hn x y h₁ h₂ (half_pos hη)
  have h₀ := A.early.2.trans A.ordered
  obtain ⟨g,hg,u,e,l,hu,he⟩ := reach_of_vector hd hn ha hQ A (hs _ h₀) (hw _ h₀) (half_pos hη)
  refine ⟨g,hg,u,e,l,hu,?_⟩
  rw [← sub_add_sub_cancel (u b) (A.w b) y]
  apply (norm_add_le _ _).trans_lt
  exact (add_lt_add he hA).trans_eq (add_halves η)

theorem planar_reach {P : Domain 2}
    {K : P.VGraph →L[ℝ] P.Velocity →L[ℝ] P.Velocity}
    (hn : Relative (V := P.VGraph) (H := P.Velocity) P.VEmbed K) (ha : Advects P K)
    {l r : Fin 2 → ℝ} (hl : ∀ i, l i < r i)
    (hQ : P.IsInteriorControl (region l r)) (h : P.ShortDrive K (region l r))
    (hs : ∀ t, t < b → LayerSolver P t b)
    (hab : a < b) (x y : P.VGraph) (hη : 0 < η) : Reach P K (region l r) 0 a b x y η :=
  reach_of_short (Or.inl rfl) hn ha hQ.2.2 h hs
    (fun t _ => planar_waves hl hQ t b) hab x y hη

end
end NavierStokes.Stress.Osc
