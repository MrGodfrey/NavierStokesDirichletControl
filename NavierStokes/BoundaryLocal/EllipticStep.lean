module

public import NavierStokes.BoundaryLocal.SobolevJet

/-! # One step of the mixed space and time estimates -/

@[expose] public section

open Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section

namespace NavierStokes.Linear

open Domain Strong

variable {d : ℕ} {D : Domain d} {B : ℝ → HilbertMap D.VGraph D.Velocity}
    {I : Set ℝ} {t R L : ℝ} {k j : ℕ} {w : ℝ → D.VGraph} {f : D.Path}
    {M : ℕ → ℕ → ℝ}

namespace LocalForm

theorem elliptic_base
    (h : LocalForm (V := D.VGraph) (H := D.Velocity) D.massInclusion B I w f)
    (hB : DriftJet D B I M) (ht : t ∈ I) (hw : JetBound (j+1) w t R)
    (hf : JetBound j f t R) :
    SobolevJet D 0 j (ellipticRhs D B w f) I t (‖D.vectorSobolev0‖ *
      (R + (2^j * M 0 j * R + ‖D.massInclusion‖*R) + ‖D.massInclusion‖*R)) := by
  have hn := h.openSet.mem_nhds ht
  have hs := h.state.deriv_of_isOpen h.openSet (m := ∞) (by simp)
  have hm := D.massInclusion.contDiff (𝕜 := ℝ) (n := ∞)
  have hv := hm.comp_contDiffOn hs
  have hy := hm.comp_contDiffOn h.state
  have ha := hB.smooth.contDiffOn.clm_apply h.state
  have hu := h.source.add (ha.sub hy)
  have h₁ := hw.lower (Nat.le_succ j)
  have h₂ := ((hB.base j t ht).clm_apply h₁ hB.smooth.contDiffOn h.state h.openSet ht).sub
    (h₁.map (h.state.contDiffAt hn) D.massInclusion) (ha.contDiffAt hn) (hy.contDiffAt hn)
  have h₃ := hf.add h₂ (h.source.contDiffAt hn) ((ha.sub hy).contDiffAt hn)
  have h₄ := h₃.sub (hw.derivative.map (hs.contDiffAt hn) D.massInclusion)
    (hu.contDiffAt hn) (hv.contDiffAt hn)
  exact ⟨_,D.vectorSobolev0.contDiff.comp_contDiffOn (hu.sub hv),fun s _ =>
    D.vectorSobolev0_apply _,h₄.map ((hu.sub hv).contDiffAt hn) _⟩

theorem elliptic_step
    (h : LocalForm (V := D.VGraph) (H := D.Velocity) D.massInclusion B I w f)
    (hB : DriftJet D B I M) (ht : t ∈ I)
    (hw : SobolevJet D (k+2) (j+1) (D.massInclusion ∘ w) I t L)
    (hf : SobolevJet D (k+1) j f I t R) :
    SobolevJet D (k+1) j (ellipticRhs D B w f) I t
      (R + 2^j * M (k+1) j * L + ‖D.vectorSobolevLower (Nat.le_succ (k+1))‖*L) := by
  obtain ⟨A,hA,hb,he⟩ := hB.lift k
  obtain ⟨U,hU,hu,hj⟩ := hw
  obtain ⟨F,hF,hf,hl⟩ := hf
  have hn := h.openSet.mem_nhds ht
  let P := D.vectorSobolevLower (Nat.le_succ (k+1))
  have hs := hU.deriv_of_isOpen h.openSet (m := ∞) (by simp)
  have hv := P.contDiff.comp_contDiffOn hs
  have ha := hA.contDiffOn.clm_apply hU
  have h₁ := (hb j t ht).clm_apply (hj.lower (Nat.le_succ _)) hA.contDiffOn hU h.openSet ht
  have h₂ := hl.add h₁ (hF.contDiffAt hn) (ha.contDiffAt hn)
  refine ⟨_,(hF.add ha).sub hv,fun s hsi => ?_,
    h₂.sub (hj.derivative.map (hs.contDiffAt hn) P) ((hF.add ha).contDiffAt hn) (hv.contDiffAt hn)⟩
  have hns := h.openSet.mem_nhds hsi
  have h₃ := (D.vectorSobolevEmbed (k+2)).hasFDerivAt.comp_hasDerivAt _
    (((hU.differentiableOn (by simp)).differentiableAt hns).hasDerivAt)
  have h₄ := D.massInclusion.hasFDerivAt.comp_hasDerivAt _
    (((h.state.differentiableOn (by simp)).differentiableAt hns).hasDerivAt)
  have heq : D.vectorSobolevEmbed (k+2) ∘ U =ᶠ[𝓝 s] D.massInclusion ∘ w := by
    filter_upwards [hns] with r hr using hu r hr
  have hd := h₃.unique (h₄.congr_of_eventuallyEq heq)
  change D.vectorSobolevEmbed (k+1) (F s + A s (U s) - P (deriv U s)) = _
  rw [map_sub,map_add,hf s hsi,he s _ _ (hu s hsi),D.vectorSobolevLower_apply,hd]
  rfl

end LocalForm

end NavierStokes.Linear
