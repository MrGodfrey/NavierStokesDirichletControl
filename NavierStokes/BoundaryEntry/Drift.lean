module

public import NavierStokes.BoundaryEntry.Splice
public import NavierStokes.BoundaryEntry.Perturbation
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # A uniform drift bound independent of the length of a splice -/

@[expose] public section

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section

namespace NavierStokes.Linear.Boundary.Entry

open Domain

variable {d : ℕ} {D : Domain d} {a b s t K L M R r : ℝ}
    {u v : D.Path} {P Q Z : Pair d}

namespace Link

variable (h : Link D a s b u v P Q)

include h

theorem spatial (hu : Track D a b u K M) (hv : Track D a s v L r) :
    ∃ W : ℝ → D.vectorSobolev 2, TimeBound a b W (M+r) ∧
      ∀ᵐ t ∂timeMeasure a b, ⇑(D.vectorSobolevEmbed 2 (W t)) =ᵐ[D.bulk] (splice P Q a s).U t := by
  obtain ⟨U,hU,he⟩ := hu.regular
  obtain ⟨V,hV,hf⟩ := hv.regular
  let χ := weight a s
  have hc := (weight_smooth a s).continuous
  have hr : ∀ t, ‖χ t‖ ≤ 1 := fun t =>
    (Real.norm_of_nonneg (weight_mem a s t).1).trans_le (weight_mem a s t).2
  have hl : ∀ t, ‖1-χ t‖ ≤ 1 := fun t =>
    (Real.norm_of_nonneg (sub_nonneg.mpr (weight_mem a s t).2)).trans_le
      (sub_le_self _ (weight_mem a s t).1)
  have hh := (hV.smul hc hr).extend_zero h.short.le h.last (fun t ht => by
    rw [Pi.smul_apply',(weight_right h.short
      (show a+2*(s-a)/3 < t by linarith [h.short,ht.1])).self_of_nhds,zero_smul])
  refine ⟨_,(hU.smul (continuous_const.sub hc) hl).add hh,?_⟩
  apply ae_join h.short.le h.last
  · filter_upwards [ae_mono (timeMeasure_mono (le_refl a) h.last) he,hf,
      ae_restrict_mem measurableSet_Ioo] with t ht ht' hs
    rw [Pi.add_apply,Pi.smul_apply',Pi.smul_apply',map_add,map_smul,map_smul,ht.1,ht'.1]
    exact h.velocity (Ioo_subset_Icc_self hs)
  filter_upwards [ae_mono (timeMeasure_mono h.short.le (le_refl b)) he,
    ae_restrict_mem measurableSet_Ioo] with t ht hs
  rw [Pi.add_apply,Pi.smul_apply',Pi.smul_apply',Pi.sub_apply,(weight_right h.short
    (show a+2*(s-a)/3 < t by linarith [h.short,hs.1])).self_of_nhds,
    zero_smul,add_zero,sub_zero,one_smul,ht.1]
  exact (h.tail (Ioo_subset_Icc_self hs)).2

theorem solenoidal_of_near (hz : ∀ t ∈ Icc a b, Z.SameNear (splice P Q a s) t)
    (ht : t ∈ Icc a b) : D.SmoothSolenoidal (Z.bg.slice t) := by
  change D.SmoothSolenoidal (Z.U t)
  rw [(hz t ht).velocity]
  exact h.solenoidal ht

end Link

variable [NeZero d]

def driftNorm {E V H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (A : E →L[ℝ] V →L[ℝ] H) := ‖A‖

def driftCost (D : Domain d) (hd : d = 2 ∨ d = 3) (a b M : ℝ) :=
  Real.sqrt (b-a) * ‖D.VEmbed‖ + driftNorm (E := D.vectorSobolev 2) (V := D.VGraph) (H := D.Velocity) (interaction D hd) * (M+1)

theorem Link.drift (hd : d = 2 ∨ d = 3) (h : Link D a s b u v P Q)
    (hz : ∀ t ∈ Icc a b, Z.SameNear (splice P Q a s) t)
    (hu : Track D a b u K M) (hv : Track D a s v L r) (hr : r ≤ 1) :
    TimeBound a b (Z.bg.forward D) (driftCost D hd a b M) := by
  obtain ⟨W,hW,he⟩ := h.spatial hu hv
  have hm := (hW.mono (add_le_add_right hr _)).map (H := HilbertMap D.VGraph D.Velocity) (interaction D hd)
  have hc := TimeBound.pointwise (X := HilbertMap D.VGraph D.Velocity) (f := fun _ => D.VEmbed) (h.short.le.trans h.last)
    (norm_nonneg D.VEmbed) aestronglyMeasurable_const (ae_of_all _ fun _ => le_rfl)
  refine (hc.sub hm).congr ?_
  filter_upwards [he,ae_restrict_mem measurableSet_Ioo] with t ht hs
  have hs' := Ioo_subset_Icc_self hs
  have hh : ⇑(D.vectorSobolevEmbed 2 (W t)) =ᵐ[D.bulk] Z.bg.slice t := by
    change _ =ᵐ[D.bulk] Z.U t
    rw [(hz _ hs').velocity]
    exact ht
  exact (forward_eq D hd (h.solenoidal_of_near hz hs') (W t) hh).symm

end NavierStokes.Linear.Boundary.Entry
