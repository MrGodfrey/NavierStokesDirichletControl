module

public import NavierStokes.Spaces.EnlargeBulk
public import NavierStokes.Spaces.NormalGraph

/-! # Zero extension of Dirichlet fields and restriction of weak derivatives -/

@[expose] public section

open Set Filter MeasureTheory
open scoped RealInnerProductSpace ContDiff Topology

noncomputable section

namespace NavierStokes.Domain.Enlargement

variable {d : ℕ} {D G : Domain d} {Γ : Set (Point d)} (h : D.Enlargement Γ)
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def onJets (A : D.Bulk E →L[ℝ] G.Bulk E) : D.Jet E →L[ℝ] G.Jet E :=
  let P := WithLp.fstL 2 ℝ (D.Bulk E) (D.Derivs E)
  let Q := WithLp.sndL 2 ℝ (D.Bulk E) (D.Derivs E)
  let B : D.Jet E →L[ℝ] G.Derivs E :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => G.Bulk E)).symm.toContinuousLinearMap ∘L
      ContinuousLinearMap.pi fun i =>
        A ∘L PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin d => D.Bulk E) i ∘L Q
  (WithLp.prodContinuousLinearEquiv 2 ℝ (G.Bulk E) (G.Derivs E)).symm.toContinuousLinearMap ∘L
    ((A ∘L P).prod B)

def extendJet : D.Jet E →ₗᵢ[ℝ] h.G.Jet E where
  toLinearMap := (onJets h.extend.toContinuousLinearMap).toLinearMap
  norm_map' z := by
    change ‖onJets h.extend.toContinuousLinearMap z‖ = _
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [WithLp.prod_norm_sq_eq_of_L2,WithLp.prod_norm_sq_eq_of_L2,
      PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2]
    congr 1
    · exact congrArg (· ^ 2) (h.extend.norm_map z.fst)
    · exact Finset.sum_congr rfl fun i _ => congrArg (· ^ 2) (h.extend.norm_map (z.snd i))

theorem extendJet_fst (z : D.Jet E) : (h.extendJet z).fst = h.extend z.fst := rfl

theorem extendJet_snd (z : D.Jet E) (i : Fin d) :
    (h.extendJet z).snd i = h.extend (z.snd i) := rfl

def restrictJet : h.G.Jet E →L[ℝ] D.Jet E := onJets h.restrict

theorem restrictJet_fst (z : h.G.Jet E) : (h.restrictJet z).fst = h.restrict z.fst := rfl

theorem restrictJet_snd (z : h.G.Jet E) (i : Fin d) :
    (h.restrictJet z).snd i = h.restrict (z.snd i) := rfl

theorem restrictJet_norm (z : h.G.Jet E) : ‖h.restrictJet z‖ ≤ ‖z‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [WithLp.prod_norm_sq_eq_of_L2,WithLp.prod_norm_sq_eq_of_L2,
    PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2]
  exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) (h.restrict_norm z.fst) _)
    (Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (h.restrict_norm (z.snd i)) _)

@[simp] theorem restrict_extendJet (z : D.Jet E) : h.restrictJet (h.extendJet z) = z := by
  apply WithLp.ofLp_injective 2
  refine Prod.ext (h.restrict_extend z.fst) ?_
  exact PiLp.ext fun i => h.restrict_extend (z.snd i)

theorem restrict_represents {z : h.G.Jet E} {f : Point d → E} (hz : h.G.Represents z f) :
    D.Represents (h.restrictJet z) f :=
  ⟨hz.1,(h.restrict_ae z.fst).trans (hz.2.1.filter_mono (ae_mono h.bulk_le)),
    fun i => (h.restrict_ae (z.snd i)).trans ((hz.2.2 i).filter_mono (ae_mono h.bulk_le))⟩

theorem extend_compact {z : D.Jet E} (hz : z ∈ D.compactJets E) :
    h.extendJet z ∈ h.G.compactJets E := by
  obtain ⟨f,hf,hc,hs⟩ := hz
  refine ⟨f,⟨hf.1,h.extend_ae_eq hf.2.1 ?_,fun i => h.extend_ae_eq (hf.2.2 i) ?_⟩,hc,hs.trans h.sub⟩
  · intro x hx
    exact image_eq_zero_of_notMem_tsupport fun h => hx (hs h)
  intro x hx
  rw [fderiv_of_notMem_tsupport ℝ (show x ∉ tsupport f from fun h => hx (hs h))]
  rfl

theorem extend_closure {z : D.Jet E} (hz : z ∈ closure (D.compactJets E)) :
    h.extendJet z ∈ closure (h.G.compactJets E) := by
  refine closure_mono ?_ (mem_closure_image h.extendJet.continuous.continuousAt hz)
  rintro _ ⟨w,hw,rfl⟩
  exact h.extend_compact hw

variable [CompleteSpace E]

theorem extend_closure_grad {z : D.Jet E} (hz : z ∈ closure (D.compactJets E)) :
    h.G.HasGrad (h.extendJet z).fst (h.extendJet z).snd := by
  have hsub : h.G.compactJets E ⊆ (h.G.gradientGraph E : Set (h.G.Jet E)) := by
    rintro w ⟨f,hf,_⟩
    exact hf.hasGrad
  exact closure_minimal hsub (h.G.gradientGraph_isClosed E) (h.extend_closure hz)

theorem extend_closure_H10 {z : D.Jet E} (hz : z ∈ closure (D.compactJets E)) :
    h.G.H10 (h.extendJet z).fst :=
  ⟨(h.extendJet z).snd,h.extend_closure_grad hz,h.extend_closure hz⟩

theorem extend_H10 {u : D.Bulk E} (hu : D.H10 u) : h.G.H10 (h.extend u) := by
  obtain ⟨g,_,hz⟩ := hu
  have he := h.extend_closure_H10 hz
  rw [extendJet_fst] at he
  exact he

theorem extend_V {u : D.Velocity} (hu : u ∈ D.V) : h.extend u ∈ h.G.V :=
  ⟨h.extend_H hu.1,h.extend_H10 hu.2⟩

def extendV : D.VGraph →ₗᵢ[ℝ] h.G.VGraph where
  toLinearMap := (h.extendJet.toLinearMap.comp D.VGraph.subtype).codRestrict h.G.VGraph fun u =>
    (h.G.mem_VGraph_iff _).mpr ⟨h.extend_V ((D.mem_VGraph_iff _).mp u.property).1,
      h.extend_closure_grad (show u.val ∈ closure (D.compactJets _) from u.property.1.2)⟩
  norm_map' u := h.extendJet.norm_map u.val

theorem extendV_apply (u : D.VGraph) :
    h.G.VEmbed (h.extendV u) = h.extend (D.VEmbed u) := rfl

variable [NeZero d]

theorem restrict_grad {z : h.G.Jet E} (hz : h.G.HasGrad z.fst z.snd) :
    D.HasGrad (h.restrictJet z).fst (h.restrictJet z).snd := by
  have hm : z ∈ closure (h.G.smoothJets E : Set (h.G.Jet E)) := hz.smooth_density
  have hs : h.restrictJet '' (h.G.smoothJets E : Set (h.G.Jet E)) ⊆
      (D.gradientGraph E : Set (D.Jet E)) := by
    rintro _ ⟨w,⟨f,hf,_⟩,rfl⟩
    exact (h.restrict_represents hf).hasGrad
  exact closure_minimal hs (D.gradientGraph_isClosed E)
    (mem_closure_image h.restrictJet.continuous.continuousAt hm)

def restrictH1 : h.G.gradientGraph E →L[ℝ] D.gradientGraph E :=
  (h.restrictJet ∘L (h.G.gradientGraph E).subtypeL).codRestrict _ fun z =>
    h.restrict_grad (z := z.val) z.property

theorem restrictH1_apply (z : h.G.gradientGraph E) :
    (h.restrictH1 z).val = h.restrictJet z.val := rfl

theorem restrictH1_norm (z : h.G.gradientGraph E) :
    ‖h.restrictH1 z‖ ≤ ‖z‖ := h.restrictJet_norm z.val

end NavierStokes.Domain.Enlargement
