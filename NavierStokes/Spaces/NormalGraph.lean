module

public import NavierStokes.Spaces.NormalLift
public import NavierStokes.Spaces.LinearBoundary
public import NavierStokes.Spaces.ExtensionFour
public import NavierStokes.Spaces.Convection
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# The mixed-boundary velocity graph

The trace is normal on the patch and vanishes elsewhere. Its scalar
normal component determines the entire trace. The closedness argument
does not require a measurable edge of the patch.
-/

@[expose] public section

namespace NavierStokes.Domain
noncomputable section

open Set MeasureTheory Filter
open scoped Topology RealInnerProductSpace

variable {d : ℕ} (D : Domain d)

def H1Embed : D.gradientGraph (Point d) →L[ℝ] D.Velocity :=
  (WithLp.fstL 2 ℝ D.Velocity (D.Derivs (Point d))).comp (D.gradientGraph (Point d)).subtypeL

@[simp] theorem H1Embed_apply (z : D.gradientGraph (Point d)) : D.H1Embed z = z.val.fst := rfl

theorem H1Embed_injective : Function.Injective D.H1Embed := by
  intro z w h
  have he : z.val.fst = w.val.fst := h
  have hg : D.HasGrad z.val.fst z.val.snd := z.property
  rw [he] at hg
  apply Subtype.ext
  apply WithLp.ofLp_injective 2
  exact Prod.ext he (hg.unique w.property)

theorem H1Embed_norm_le (z : D.gradientGraph (Point d)) : ‖D.H1Embed z‖ ≤ ‖z‖ :=
  WithLp.norm_fst_le D.Velocity z.val

variable (Γ : Set (Point d))

def NormalGraph : Submodule ℝ (D.gradientGraph (Point d)) :=
  (D.VNormalSpace Γ).comap D.H1Embed.toLinearMap

theorem mem_NormalGraph_iff (z : D.gradientGraph (Point d)) :
    z ∈ D.NormalGraph Γ ↔ z.val.fst ∈ D.VNormal Γ := Iff.rfl

theorem offPatchZero_isClosed {E : Type*} [NormedAddCommGroup E] :
    IsClosed {a : D.Wall E | D.OffPatchZero Γ a} := by
  apply isClosed_of_closure_subset
  intro x hx
  obtain ⟨f,hf,hx⟩ := mem_closure_iff_seq_limit.mp hx
  obtain ⟨k,_,h⟩ := (tendstoInMeasure_of_tendsto_Lp hx).exists_seq_tendsto_ae
  have hm : ∀ᵐ t ∂D.surface, ∀ n, t ∉ Γ → f n t = 0 := ae_all_iff.mpr hf
  filter_upwards [h,hm] with t ht ht'
  intro hΓ
  exact tendsto_nhds_unique ht
    (tendsto_const_nhds.congr' (Eventually.of_forall fun n => (ht' (k n) hΓ).symm))

theorem mem_NormalGraph_trace [NeZero d] (z : D.gradientGraph (Point d)) :
    z ∈ D.NormalGraph Γ ↔ D.DivFree z.val.fst ∧
      D.normalWall (D.componentWall (D.traceMap (Point d) z)) = D.traceMap (Point d) z ∧
      D.OffPatchZero Γ (D.componentWall (D.traceMap (Point d) z)) := by
  rw [D.mem_NormalGraph_iff, mem_VNormal_iff_scalar]
  constructor
  · rintro ⟨hd,a,ha,ho⟩
    rw [(hasTrace_iff_traceMap z).mp ha, D.component_normalWall]
    exact ⟨hd,rfl,ho⟩
  · rintro ⟨hd,he,ho⟩
    exact ⟨hd,_,(hasTrace_iff_traceMap z).mpr he.symm,ho⟩

theorem normalGraph_isClosed [NeZero d] :
    IsClosed (D.NormalGraph Γ : Set (D.gradientGraph (Point d))) := by
  let T := D.traceMap (Point d)
  let A := D.componentWall ∘L T
  have hD : IsClosed {z : D.gradientGraph (Point d) | D.DivFree z.val.fst} :=
    (Submodule.span ℝ (D.testGradients D.carrier)).isClosed_orthogonal.preimage D.H1Embed.continuous
  have hn := isClosed_eq (D.normalWall.continuous.comp A.continuous) T.continuous
  have ho := (D.offPatchZero_isClosed Γ (E := ℝ)).preimage A.continuous
  have he : (D.NormalGraph Γ : Set (D.gradientGraph (Point d))) =
      {z | D.DivFree z.val.fst} ∩ ({z | D.normalWall (A z) = T z} ∩
      {z | D.OffPatchZero Γ (A z)}) := Set.ext (D.mem_NormalGraph_trace Γ)
  rw [he]
  exact hD.inter (hn.inter ho)

instance normalGraph_complete [NeZero d] : CompleteSpace (D.NormalGraph Γ) :=
  completeSpace_coe_iff_isComplete.mpr (D.normalGraph_isClosed Γ).isComplete

def normalEmbed : D.NormalGraph Γ →L[ℝ] D.Velocity :=
  D.H1Embed.comp (D.NormalGraph Γ).subtypeL

@[simp] theorem normalEmbed_apply (z : D.NormalGraph Γ) :
    D.normalEmbed Γ z = z.val.val.fst := rfl

theorem normalEmbed_mem (z : D.NormalGraph Γ) : D.normalEmbed Γ z ∈ D.VNormal Γ := z.property

theorem normalEmbed_divFree (z : D.NormalGraph Γ) : D.DivFree (D.normalEmbed Γ z) :=
  (D.normalEmbed_mem Γ z).1

theorem normalEmbed_hasGrad (z : D.NormalGraph Γ) :
    D.HasGrad (D.normalEmbed Γ z) z.val.val.snd := z.val.property

theorem normalEmbed_norm_le (z : D.NormalGraph Γ) : ‖D.normalEmbed Γ z‖ ≤ ‖z‖ :=
  D.H1Embed_norm_le z.val

theorem normalEmbed_injective : Function.Injective (D.normalEmbed Γ) :=
  fun _ _ h => Subtype.ext (D.H1Embed_injective h)

theorem range_normalEmbed : range (D.normalEmbed Γ) = D.VNormal Γ := by
  refine Subset.antisymm (range_subset_iff.mpr (D.normalEmbed_mem Γ)) ?_
  intro u hu
  obtain ⟨a,ha,_⟩ := hu.2
  obtain ⟨g,hg⟩ := ha.h1
  exact ⟨⟨⟨WithLp.toLp 2 (u,g),hg⟩,hu⟩,rfl⟩

def normalEquiv : D.NormalGraph Γ ≃ₗ[ℝ] D.VNormalSpace Γ :=
  LinearEquiv.ofBijective ((D.normalEmbed Γ).toLinearMap.codRestrict (D.VNormalSpace Γ)
    (D.normalEmbed_mem Γ)) (by
      refine ⟨fun _ _ h => D.normalEmbed_injective Γ (congrArg Subtype.val h), ?_⟩
      rintro ⟨u,hu⟩
      obtain ⟨v,hv⟩ := (D.range_normalEmbed Γ ▸ hu : u ∈ range (D.normalEmbed Γ))
      exact ⟨v,Subtype.ext hv⟩)

@[simp] theorem normalEquiv_apply (z : D.NormalGraph Γ) :
    (D.normalEquiv Γ z).val = D.normalEmbed Γ z := rfl

def normalEmbedFour (hd : d = 2 ∨ d = 3) : D.NormalGraph Γ →L[ℝ] D.VelocityFour :=
  (D.fourEmbed (Point d) hd).comp (D.NormalGraph Γ).subtypeL

theorem normalEmbedFour_ae (hd : d = 2 ∨ d = 3) (z : D.NormalGraph Γ) :
    ⇑(D.normalEmbedFour Γ hd z) =ᵐ[D.bulk] ⇑(D.normalEmbed Γ z) := fourEmbed_ae hd z.val

end
end NavierStokes.Domain
