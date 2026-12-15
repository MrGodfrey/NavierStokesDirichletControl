module

public import NavierStokes.Stress.RotationStress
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

theorem rebuild (hn : Relative (V := D.VGraph) (H := D.Velocity) D.VEmbed N)
    (A : D.VectorArc N Q a τ b x) (hf : ∀ i, Inside (Ioo A.start b ×ˢ Q) (f i))
    {u : ℝ → D.VGraph} {r g : D.Path}
    (hu : Solution (V := D.VGraph) (H := D.Velocity) D.VEmbed N A.start b (A.w A.start)
      (Pressure.bodySlice D (vectorSmooth f).continuous) u r g) :
    ∃ B : D.VectorArc N Q a τ b x, B.start = A.start ∧ components B.smooth = f ∧ B.w b = u b := by
  obtain ⟨hc,hs⟩ := vectorInside hf
  have hab := A.early.2.trans A.ordered
  have he₀ : Pressure.bodySlice D (vectorSmooth f).continuous =ᵐ[timeMeasure a A.start] 0 :=
    bodySlice_zero (vectorSmooth f).continuous (fun t ht z =>
      image_eq_zero_of_notMem_tsupport (fun h' => (not_lt.mpr ht.2.le) (hs h').1.1))
  have h₁ := (A.free.replace_force he₀.symm).append hu A.early.1.le hab.le
  obtain ⟨c,hc',W,R,G,hW⟩ := hn.free_next D.VEmbed_isCompactOperator D.VEmbed_injective b
    (joinPath A.start A.w u b)
  have he₁ : Pressure.bodySlice D (vectorSmooth f).continuous =ᵐ[timeMeasure b c] 0 :=
    bodySlice_zero (vectorSmooth f).continuous (fun t ht z =>
      image_eq_zero_of_notMem_tsupport (fun h' => (not_lt.mpr ht.1.le) (hs h').1.2))
  have h₂ := h₁.append (hW.replace_force he₁.symm) (A.early.1.trans hab).le hc'.le
  refine ⟨⟨A.start,c,A.early,A.ordered,hc',vectorForce f,vectorSmooth f,hc,hs,_,_,_,h₂⟩,rfl,?_,?_⟩
  · funext i
    apply Subtype.ext
    rfl
  change joinPath b (joinPath A.start A.w u) W b = u b
  rw [joinPath_left le_rfl,joinPath_right hab]

theorem subtract_inside {e : Fin 3 → Smooth (SpaceTime 3)} (hf : ∀ i, Inside (I ×ˢ Q) (f i))
    (he : ∀ i, Inside (I ×ˢ Q) (e i)) (i : Fin 3) : Inside (I ×ˢ Q) ((f-e) i) :=
  ⟨(hf i).1.sub (he i).1,(supportedFields _).sub_mem (hf i).2 (he i).2⟩

theorem perturbed_eq {F : Force 3} (hF : ContDiff ℝ ∞ F)
    (e : Fin 3 → Smooth (SpaceTime 3)) (z : SpaceTime 3) :
    F z = vectorForce (components hF - e) z + vectorForce e z := by
  ext i
  exact (sub_add_cancel (F z i) (ev z (e i))).symm


set_option maxHeartbeats 650000 in
theorem insert_stress (hn : Relative (V := D.VGraph) (H := D.Velocity) D.VEmbed N)
    (ha : Advects D N) {l r : Fin 3 → ℝ} (hl : ∀ i, l i < r i)
    (hQ : D.IsInteriorControl (region l r))
    (A : D.VectorArc N (region l r) a τ b x) (h : Balanced D (components A.smooth))
    (hη : 0 < η) :
    ∃ B : D.VectorArc N (region l r) a τ b x,
      Cancelled D (Ioo B.start b) (region l r) (components B.smooth) ∧ ‖B.w b - A.w b‖ < η := by
  obtain ⟨U,p,hu,hp,hU⟩ := A.classical (Or.inr rfl) hn ha
  have hab := A.early.2.trans A.ordered
  obtain ⟨M,hM,hm⟩ := size_bound D A.start b (U := U) hu
  obtain ⟨R,hR⟩ := D.compact_closure.exists_bound_of_continuousOn D.continuous_wallDist.continuousOn
  obtain ⟨C,hC,hc⟩ := Remainder.small_drive hn ha (max M (R*M)) (b-A.start)
  obtain ⟨ε,hε,hε'⟩ := exists_between (div_pos (lt_min zero_lt_one hη) hC)
  have hlt := lt_min_iff.mp ((lt_div_iff₀' hC).mp hε')
  have hf := components_inside A.smooth A.compact A.support
  obtain ⟨e,he,he',hz⟩ := perturbed_force hl hQ isOpen_Ioo hf h hε
  obtain ⟨u,s,g,hs,hu'⟩ := hc (U := U) (p := p)
    (vectorSmooth (components A.smooth - e)).continuous (vectorSmooth e).continuous
    hab.le le_rfl hε.le hlt.1 hu (fun t _ => scalar_slice hp t)
    (fun t ht z hz => ((hU t ht).2.2 z hz).1) (fun t ht => (hU t ht).2.1)
    (fun t ht z hz => ((hU t ht).2.2 z hz).2.trans (perturbed_eq A.smooth e _))
    (fun t ht z hz => le_max_of_le_left ((size_fst _ _).trans
      (hm t (Ioo_subset_Icc_self ht) z (subset_closure hz))))
    (fun t ht z hz => le_max_of_le_right (mul_le_mul
      ((le_abs_self _).trans (hR z (subset_closure hz)))
      ((size_snd _ _).trans (hm t (Ioo_subset_Icc_self ht) z (subset_closure hz)))
      (norm_nonneg _) ((norm_nonneg _).trans (hR z (subset_closure hz)))))
    (fun t _ => he' t) (hU _ (left_mem_Icc.mpr hab.le)).1 (hU _ (right_mem_Icc.mpr hab.le)).1
  obtain ⟨B,hB,hF,hb⟩ := rebuild hn A (subtract_inside hf he) hs
  exact ⟨B,by rwa [hB,hF],by rw [hb];exact hu'.trans_lt hlt.2⟩

end
end NavierStokes.Stress.Rotation
