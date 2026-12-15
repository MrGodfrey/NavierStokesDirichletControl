module

public import NavierStokes.Layers.SmallVent
import Mathlib.Tactic.Module

/-! # A complete small-amplitude layer for one real frequency -/

@[expose] public section
noncomputable section

open Set Filter
open scoped ContDiff Topology RealInnerProductSpace

namespace NavierStokes.Domain.TubeWidth

open Layers

variable {d : ℕ} [NeZero d] {D : Domain d} (T : D.TubeWidth) {a b : ℝ}
  {A : Flow d} {f : Profile} {Z : Set ℝ}

theorem patch_first (hZ : Z ⊆ Icc a b) (hs : ContDiff ℝ ∞ A.uncurry)
    (ht : ∀ t, ∀ y ∈ frontier D.carrier, ⟪D.normal y,A t y⟫ = 0)
    (hz : ∀ t ∈ Z, A t = 0) (hf : Cell f) :
    ∃ L R, T.Balanced (Icc a b) L ∧
      T.Patch (Icc a b) Z ((fun δ => δ • T.moving A f δ) + L) R
        (fun δ t x => (δ * f 0 (t/δ^2)) • A t x) := by
  obtain ⟨H⟩ := T.repair_exists hs ht a b
  have hm := T.patch_moving isCompact_Icc hZ hs ht hz hf H id
    (fun δ hδ h1 => by simpa [Real.norm_of_nonneg hδ.le])
  have hu := T.tau_smooth H
  have hv := T.tau_tangent H
  have hw := hf.radialTail_spec.1.section_trig 0
  have hk := T.patch_vent (I := Icc a b) isCompact_Icc hu hv
    (fun t h => T.tau_zero H (hZ h) (hz t h)) hw
  refine ⟨_,_,T.second_balanced isCompact_Icc hu hv hw.vent_mem,(hm.add hk).replace ?_⟩
  intro δ t _ x _
  simp only [Pi.add_apply,id_eq]
  module

omit [NeZero d] in
theorem bend_zero {t : ℝ} (hz : A t = 0) : T.bend A t = 0 := by
  have he : T.mainWeight (A t) = 0 := by
    rw [hz]
    funext x
    by_cases hx : x ∈ T.tube
    · simp [mainWeight,extend,hx,layer,sample,mainJet]
    · exact indicator_of_notMem hx _
  funext x
  simp [bend,he,curvature]

theorem cosine_patch (hZ : Z ⊆ Icc a b) (hs : ContDiff ℝ ∞ A.uncurry)
    (ht : ∀ t, ∀ y ∈ frontier D.carrier, ⟪D.normal y,A t y⟫ = 0)
    (hz : ∀ t ∈ Z, A t = 0) {n : ℕ} (hn : 0 < n) :
    ∃ L R, T.Balanced (Icc a b) L ∧
      T.Patch (Icc a b) Z L R
        (fun δ t x => -Real.cos (n * (t / δ^2)) • A t x) := by
  obtain ⟨H⟩ := T.repair_exists hs ht a b
  let f := peel n (-1)
  let g := peel n (1 / root n)
  have hf : Cell f := peel_mem hn _
  have hg : Cell g := peel_mem hn _
  have he : ∀ z θ, heat f z θ = 0 := peel_heat hn _
  have hu : ∀ z θ, heat (radialTail f) z θ = 0 := by
    unfold f
    rw [peel_tail hn]
    exact peel_heat hn _
  have hv : ∀ θ, radialTail f 0 θ = -g 0 θ := by
    intro θ
    unfold f g
    rw [peel_tail hn,peel_wall,peel_wall,neg_div]
    simp [wave]
  have h₀ := T.patch_moving isCompact_Icc hZ hs ht hz hf H (fun _ => 1) (by simp)
  simp only [one_smul,one_mul,mul_one] at h₀
  have h₁ := T.coupled_balanced (I := Icc a b) isCompact_Icc hs ht hf hf.resonant_mem
    he hu (resonant_heat hf he)
  obtain ⟨U,B,hU,hB⟩ := T.patch_first hZ (T.bend_smooth hs) (T.bend_tangent hs ht)
    (fun t h => T.bend_zero (hz _ h)) hf.resonant_mem
  obtain ⟨V,C,hV,hC⟩ := T.patch_first hZ (T.tau_smooth H) (T.tau_tangent H)
    (fun t h => T.tau_zero H (hZ h) (hz t h)) hg
  have h₂ := T.first_balanced (I := Icc a b) isCompact_Icc (T.tau_smooth H) (T.tau_tangent H)
    hg (peel_heat hn _)
  have h := (h₀.add hB).add hC
  rw [← add_assoc (T.moving A f)] at h
  refine ⟨_,_,(h₁.add hU).add (h₂.add hV),h.replace ?_⟩
  intro δ t _ x _
  simp only [Pi.add_apply,hv,resonant,zero_mul,mul_zero,zero_smul,add_zero]
  rw [show f 0 (t/δ^2) = _ from peel_cos n _]
  module

end NavierStokes.Domain.TubeWidth
