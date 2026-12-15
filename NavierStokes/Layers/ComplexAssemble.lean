module

public import NavierStokes.Layers.ComplexBasis
import Mathlib.Tactic.Module

/-! # A complete small-amplitude layer for one complex amplitude -/

@[expose] public section
noncomputable section

open Set Filter
open scoped ContDiff Topology RealInnerProductSpace

namespace NavierStokes.Domain.TubeWidth

open Layers

variable {d : ℕ} [NeZero d] {D : Domain d} (T : D.TubeWidth) {a b : ℝ}
  {A : Flow d} {f : Profile} {Z : Set ℝ}

theorem repair_exists_eq (hA : ContDiff ℝ ∞ A.uncurry)
    (ht : ∀ t, ∀ y ∈ frontier D.carrier, ⟪D.normal y,A t y⟫ = 0) (a b : ℝ) :
    ∃ H : Repair D (Icc a b) A, ∀ t ∈ Icc a b, EqOn (H.R t) (T.repair (D.surfaceDiv (A t))) (closure D.carrier) := by
  have hs (t) : ContDiff ℝ ∞ (A t) := hA.comp ((contDiff_const (c := t)).prodMk contDiff_id)
  let q := fun t => D.surfaceDiv (A t)
  have hq : D.ScalarFamily q := (surfaceDiv_family (D := D) hA).contDiffOn
  obtain ⟨H,he⟩ := T.potential_exists hq
    (fun t => surfaceDiv_integral_zero (hs t) (ht t)) a b
  refine ⟨⟨H,fun t ht x hx => ?_,fun t ht ha x hx => ?_⟩,he⟩
  · rw [he t ht (frontier_subset_closure hx),T.repair_normal (hq.spatial t) hx]
  · have hz : q t = 0 := by funext y; simp [q,ha,surfaceDiv]
    rw [he t ht hx,hz,T.repair_zero hx]

theorem patch_first_split (hZ : Z ⊆ Icc a b) (hs : ContDiff ℝ ∞ A.uncurry)
    (ht : ∀ t, ∀ y ∈ frontier D.carrier, ⟪D.normal y,A t y⟫ = 0)
    (hz : ∀ t ∈ Z, A t = 0) (hf : Cell f) :
    ∃ L R, T.Balanced (Icc a b) L ∧ Outer D (Icc a b) R ∧
      T.Patch (Icc a b) Z ((fun δ => δ • T.moving A f δ) + L) (fun δ => δ • R δ)
        (fun δ t x => (δ * f 0 (t/δ^2)) • A t x) := by
  obtain ⟨H⟩ := T.repair_exists hs ht a b
  have hm := T.patch_moving isCompact_Icc hZ hs ht hz hf H id
    (fun δ hδ h1 => by simpa [Real.norm_of_nonneg hδ.le])
  have hu := T.tau_smooth H
  have hv := T.tau_tangent H
  have hw := hf.radialTail_spec.1.section_trig 0
  have hk := T.patch_vent (I := Icc a b) isCompact_Icc hu hv
    (fun t h => T.tau_zero H (hZ h) (hz t h)) hw
  let R := H.oscillate (fun _ => 1) (radialTail f 0)
  have ho : Outer D (Icc a b) R := H.oscillate_outer isCompact_Icc hw (by simp)
  have h := hm.add hk
  rw [add_zero,show H.oscillate id (radialTail f 0) = fun δ => δ • R δ by
    funext δ t x; simp [R,Potential.oscillate,smul_smul,mul_assoc]] at h
  refine ⟨_,_,T.second_balanced isCompact_Icc hu hv hw.vent_mem,ho,h.replace ?_⟩
  intro δ t _ x _
  simp only [Pi.add_apply,id_eq]
  module

theorem complex_patch (hZ : Z ⊆ Icc a b) (hs : ContDiff ℝ ∞ A.uncurry)
    (ht : ∀ t, ∀ y ∈ frontier D.carrier, ⟪D.normal y,A t y⟫ = 0)
    (hz : ∀ t ∈ Z, A t = 0) {n : ℕ} (hn : 0 < n) (u : ℂ) :
    ∃ L R V, T.Balanced (Icc a b) L ∧ Outer D (Icc a b) V ∧
      T.Patch (Icc a b) Z L R
        (fun δ t x => -wave n u (t / δ^2) • A t x) ∧
      ∀ δ t, t ∈ Icc a b → ∀ x ∈ D.carrier,
        R δ t x = δ • (wave n (-u / root n) (t/δ^2) • T.repair (D.surfaceDiv (A t)) x)
          + δ • V δ t x := by
  obtain ⟨H,hH⟩ := T.repair_exists_eq hs ht a b
  let f := peel n (-u)
  let g := peel n (u / root n)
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
  obtain ⟨U,B,hU,hB',hB⟩ := T.patch_first_split hZ (T.bend_smooth hs) (T.bend_tangent hs ht)
    (fun t h => T.bend_zero (hz _ h)) hf.resonant_mem
  obtain ⟨V,C,hV,hC',hC⟩ := T.patch_first_split hZ (T.tau_smooth H) (T.tau_tangent H)
    (fun t h => T.tau_zero H (hZ h) (hz t h)) hg
  have h₂ := T.first_balanced (I := Icc a b) isCompact_Icc (T.tau_smooth H) (T.tau_tangent H)
    hg (peel_heat hn _)
  have h := (h₀.add hB).add hC
  rw [← add_assoc (T.moving A f)] at h
  refine ⟨_,_,_,(h₁.add hU).add (h₂.add hV),hB'.add hC',h.replace ?_,?_⟩
  · intro δ t _ x _
    simp only [Pi.add_apply,hv,resonant,zero_mul,mul_zero,zero_smul,add_zero]
    rw [show f 0 (t/δ^2) = -wave n u (t/δ^2) by simp [f,peel_wall,wave]]
    module
  · intro δ t ht' x hx
    simp only [Pi.add_apply,Pi.smul_apply,Potential.oscillate,hH t ht' (subset_closure hx),
      f,peel_tail hn,peel_wall]
    module

end NavierStokes.Domain.TubeWidth
