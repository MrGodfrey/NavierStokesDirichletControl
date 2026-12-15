module

public import NavierStokes.Stress.RotationMoments
public import NavierStokes.Stress.OscPlanar
import Mathlib.Tactic.Ring

@[expose] public section

namespace NavierStokes.Stress.Rotation

noncomputable section

open Set Smooth Filter Topology
open scoped ContDiff RealInnerProductSpace Distributions

open Domain Line

open External External.Rigid MeasureTheory BoxVolume

variable {D : Domain 3} {I K : Set ℝ} {Q : Set (Point 3)} {f : Fin 3 → Smooth (SpaceTime 3)}

open Osc

variable {J : Type} [Fintype J] {w : StressFamily (SpaceTime 3) (Fin 3) J}
    {S : Set (SpaceTime 3)} {ε : ℝ}

def vectorForce (f : Fin 3 → Smooth (SpaceTime 3)) : Force 3 :=
  Function.uncurry (assemble f)

theorem vectorSmooth (f : Fin 3 → Smooth (SpaceTime 3)) :
    ContDiff ℝ ∞ (vectorForce f) := assemble_smooth f

theorem vectorInside (hf : ∀ i, Inside S (f i)) :
    HasCompactSupport (vectorForce f) ∧ tsupport (vectorForce f) ⊆ S := by
  obtain ⟨B,hB,hs,hb⟩ := common_support (fun i => (hf i).1) (fun i => (hf i).2)
  have ht : tsupport (vectorForce f) ⊆ B := by
    apply closure_minimal _ hB.isClosed
    intro z hz
    by_contra hn
    apply hz
    ext i
    exact (hb i).off z hn
  exact ⟨hB.of_isClosed_subset (isClosed_tsupport _) ht,ht.trans hs⟩

theorem small_stress (h : NormalizedFamily D.carrier S 2 f w) (hε : 0 < ε) :
    ∃ N : ℝ, 1 ≤ N ∧
      ∀ t, ‖Pressure.bodySlice D (vectorSmooth (w.err N)).continuous t‖ ≤ ε := by
  obtain ⟨A,hA,ha⟩ := h.estimate 0
  obtain ⟨δ,hδ,h₁,hb⟩ := small_scale D zero_lt_one (A := 3*A) (by positivity) le_rfl hε
  have hn : 1 ≤ δ⁻¹ := one_le_inv₀ hδ |>.mpr h₁
  refine ⟨δ⁻¹,hn,fun t => hb _ _ ?_⟩
  intro x _
  rw [zero_mul,add_zero,← sum_axis (vectorForce _ _)]
  apply (norm_sum_le _ _).trans
  have hc (i : Fin 3) : ‖vectorForce (w.err δ⁻¹) (t,x) i • axis i‖ ≤ δ*A := by
    rw [norm_smul,axis_norm,mul_one]
    have he := ha δ⁻¹ hn i 0 le_rfl (t,x)
    rw [norm_iteratedFDeriv_zero,inv_inv] at he
    exact he.trans (mul_le_mul_of_nonneg_right
      (by rw [sq];exact mul_le_of_le_one_right hδ.le h₁) hA)
  apply (Finset.sum_le_sum (fun i _ => hc i)).trans
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
  exact le_of_eq (by ring)

theorem vertical_waves (hk : IsCompact S) (hs : S ⊆ I ×ˢ Q) (hq : Q ⊆ D.carrier)
    (h : NormalizedFamily D.carrier S 2 f w) (N : ℝ) :
    ∃ V : J → Wave D I Q 2, ∀ l, (V l).F = meanForce (spatialAxes 3).d (w.P N l) := by
  have hv (l : J) := h.vertical N l
  simp_rw [h.eqP] at hv
  refine ⟨fun l => ofVertical hk hs hq (h.hψ N l) (hv l),fun l => ?_⟩
  rw [h.eqP]
  rfl


def Cancelled (D : Domain 3) (I : Set ℝ) (Q : Set (Point 3))
    (f : Fin 3 → Smooth (SpaceTime 3)) :=
  ∃ (L : Type) (_ : Fintype L) (W : L → Wave D I Q 2) (p : Smooth (SpaceTime 3)),
    Inside (I ×ˢ Q) p ∧ ∀ i, i ≠ 2 → corrected f W p i = 0

theorem stress_cancel {L : Type} [Fintype L] (W : L → Wave D I Q 2)
    (hk : IsCompact S) (hs : S ⊆ I ×ˢ Q) (hq : Q ⊆ D.carrier)
    (h : NormalizedFamily D.carrier S 2 (amended f W) w) (N : ℝ) (hn : 1 ≤ N) :
    Cancelled D I Q (f - w.err N) := by
  obtain ⟨V,hV⟩ := vertical_waves hk hs hq h N
  refine ⟨L ⊕ J,inferInstance,Sum.elim W V,w.p N,
    ⟨(h.hp N).compact hk,Subset.trans (h.hp N) hs⟩,?_⟩
  intro i hi
  have he := h.balance N hn i
  rw [ite_eq_right hi,zero_add,amended] at he
  simp only [corrected,Pi.sub_apply,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,hV]
  rw [← he]
  abel

theorem perturbed_force {l r : Fin 3 → ℝ} (hl : ∀ i, l i < r i)
    (hQ : D.IsInteriorControl (region l r)) (ho : IsOpen I)
    (hf : ∀ i, Inside (I ×ˢ region l r) (f i)) (h : Balanced D f) (hε : 0 < ε) :
    ∃ e : Fin 3 → Smooth (SpaceTime 3), (∀ i, Inside (I ×ˢ region l r) (e i)) ∧
      (∀ t, ‖Pressure.bodySlice D (vectorSmooth e).continuous t‖ ≤ ε) ∧
      Cancelled D I (region l r) (f-e) := by
  obtain ⟨s,W,hm⟩ := cancel_moments h hf ho hQ
  have hg := amended_inside hf W
  obtain ⟨B,w,hB,hs,_,hw⟩ := compactstress hl ho hQ.2.2 _ (fun i => (hg i).1)
    (fun i => (hg i).2) hm
  obtain ⟨N,hn,he⟩ := small_stress hw hε
  exact ⟨w.err N,fun i => ⟨(hw.herr N i).compact hB,Subset.trans (hw.herr N i) hs⟩,he,
    stress_cancel W hB hs hQ.2.2 hw N hn⟩

end
end NavierStokes.Stress.Rotation
