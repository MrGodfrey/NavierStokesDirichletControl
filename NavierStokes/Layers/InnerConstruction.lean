module

public import NavierStokes.Layers.InnerOuter

/-! # Construction of all the inner fields and the resulting rapid approximations -/

@[expose] public section
noncomputable section

open Set Filter
open scoped ContDiff Topology RealInnerProductSpace

namespace NavierStokes.Domain

open Layers TubeWidth

variable {d : ℕ} [NeZero d] (D : Domain d)

set_option maxHeartbeats 1200000 in
theorem innerConstruction : D.InnerConstruction := by
  intro B Q ε κ hε hκ S T G A b hB hf hm hn c hc
  let a := S.A.carrierModes A
  have hb : b.Active ε := fun i => (hB i).1
  have hlink := S.A.principal_link T hB hf hn
  obtain ⟨w,hw⟩ := T.outerSlope_exists (Series.fourier a) (S.A.carrier_parallel A)
  obtain ⟨I,iI,R,hr⟩ := roster_exists (S.A.firstSource_inner T A hw b G.field)
  let K := R.driven D b hb
  have hk : K.Tangent D := R.driven_tangent D b hb
  obtain ⟨b₁,h₁⟩ := K.link T hk
  have he := scaled_outerY b b₁ b₁ c c hw G.field tangent_zero
  obtain ⟨P,F,Q₁,hp,hQ,hu⟩ := S.A.firstResidual_expansion T he hr b hb
  obtain ⟨J,iJ,R',hr'⟩ := roster_exists hQ
  have ha : (b₁.append c).Active ε :=
    FourierSum.Active.append (fun i => (h₁.1 i).1) (fun j => (hc j).1)
  let V := R'.driven D (b₁.append c) ha
  have hv : V.Tangent D := R'.driven_tangent D (b₁.append c) ha
  obtain ⟨b₂,h₂⟩ := V.link T hv
  obtain ⟨Z,hZ,hdiv,hV⟩ := R'.free_mean T (b₁.append c) ha
  obtain ⟨P',F',hp',hd⟩ := T.second_cancel hQ hr' (b₁.append c) ha
  refine ⟨_,_,inferInstance,inferInstance,b₁,b₂,Z,h₁.1,h₂.1,hZ.smooth,hZ.support,
    fun t _ x _ => hdiv t x,fun t _ => hZ.tangent t,?_⟩
  intro M iM c₂ hc₂
  have ha' : (b₂.append c₂).Active ε :=
    FourierSum.Active.append (fun i => (h₂.1 i).1) (fun j => (hc₂ j).1)
  let W := lastLayer D (b₂.append c₂) ha'
  have hl : W.Tangent D := lastLayer_tangent D _ _
  have hy := scaled_outerY b b₁ b₂ c c₂ hw G.field hZ
  have hM := ((V.physical_spatial T hv).toOrdered).supplement
    (W.physical_spatial T hl).toOrdered
  have hR := hd _ (hu _ _ hy hM)
  refine S.A.close_layer T hε hκ (outerY_smooth a b b₁ b₂ c c₂ G.field hZ.smooth)
    hk hv hl hp hp' hR ?_
  intro δ hδ _ t ht x hx
  exact S.A.fast_wall T A hlink h₁ h₂ hc hc₂ ha'
    (fun _ ht _ hx θ => S.driven_trace T G A b hf hm hn hw hr hb ht hx θ)
    hV hδ ht hx

theorem buildsLayers : D.BuildsLayers := InnerConstruction.buildsLayers (D := D) (innerConstruction D)

end NavierStokes.Domain
