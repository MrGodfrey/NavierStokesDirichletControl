module

public import NavierStokes.Stokes.PressureDensity
public import NavierStokes.Potential.ScalarCompact

/-! # Divergence on the Dirichlet graph, its mean and its kernel -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ContDiff RealInnerProductSpace

namespace NavierStokes.Domain

variable {d : ℕ} (D : Domain d)

abbrev H10Graph := (D.compactJetSpace (Point d)).topologicalClosure

def MeanZero : Submodule ℝ (D.Bulk ℝ) := D.scalarMass.ker

instance meanZeroComplete : CompleteSpace D.MeanZero :=
  completeSpace_coe_iff_isComplete.mpr D.scalarMass.isClosed_ker.isComplete

theorem h10Graph_hasGrad (z : D.H10Graph) : D.HasGrad z.val.fst z.val.snd := by
  have hs : D.compactJets (Point d) ⊆ (D.gradientGraph (Point d) : Set _) := by
    rintro _ ⟨_,hf,_⟩
    exact hf.hasGrad
  exact closure_minimal hs (D.gradientGraph_isClosed (Point d)) z.property

theorem h10Graph_h10 (z : D.H10Graph) : D.H10 z.val.fst :=
  ⟨z.val.snd,D.h10Graph_hasGrad z,z.property⟩

def traceDerivs : D.Derivs (Point d) →L[ℝ] D.Bulk ℝ :=
  ∑ i : Fin d, ((EuclideanSpace.proj (𝕜 := ℝ) i).compLpL 2 D.bulk) ∘L
    PiLp.proj 2 (fun _ => D.Velocity) i

theorem traceDerivs_ae (g : D.Derivs (Point d)) :
    ⇑(D.traceDerivs g) =ᵐ[D.bulk] Gauss.weakDiv D g := by
  rw [traceDerivs,sum_apply]
  refine (Lp.coeFn_finsetSum _ _).trans ?_
  filter_upwards [eventually_all.mpr (fun i => (EuclideanSpace.proj (𝕜 := ℝ) i).coeFn_compLp
    (g i))] with x hx
  rw [Finset.sum_apply]
  exact Finset.sum_congr rfl fun i _ => hx i

def vToDirichlet : D.VGraph →L[ℝ] D.H10Graph :=
  (D.VGraph.subtypeL).codRestrict D.H10Graph fun z => z.property.1.2

variable [NeZero d]

theorem h10Graph_ibp (z : D.H10Graph) {φ : Point d → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    (∫ x, φ x * D.traceDerivs z.val.snd x ∂D.bulk) +
      (∫ x, ⟪gradient φ x,z.val.fst x⟫ ∂D.bulk) = 0 := by
  have he := HasTrace.green hφ (D.h10Graph_hasGrad z) (D.h10Graph_h10 z).zero_trace
  have hd : (∫ x, φ x * D.traceDerivs z.val.snd x ∂D.bulk) =
      ∫ x, φ x * Gauss.weakDiv D z.val.snd x ∂D.bulk := by
    apply integral_congr_ae
    filter_upwards [D.traceDerivs_ae z.val.snd] with x hx
    rw [hx]
  rw [hd]
  apply (mul_eq_zero.mp (he.symm.trans ?_)).resolve_left
    (NNReal.coe_ne_zero.mpr (Area.surfaceScale_pos d).ne')
  apply integral_eq_zero_of_ae
  filter_upwards [Lp.coeFn_zero (Point d) 2 D.surface] with x hx
  change (0 : D.Wall (Point d)) x = 0 at hx
  rw [hx,inner_zero_right,mul_zero]
  rfl

theorem traceDerivs_mass (z : D.H10Graph) : D.scalarMass (D.traceDerivs z.val.snd) = 0 := by
  rw [scalarMass_eq]
  have h := D.h10Graph_ibp z (φ := Function.const _ 1) contDiff_const
  simp only [gradient_const, inner_zero_left, integral_zero, add_zero] at h
  simpa using h

def divergence : D.H10Graph →L[ℝ] D.MeanZero :=
  (D.traceDerivs ∘L (WithLp.sndL 2 ℝ D.Velocity (D.Derivs (Point d))) ∘L
    D.H10Graph.subtypeL).codRestrict D.MeanZero (D.traceDerivs_mass)

theorem divergence_val (z : D.H10Graph) :
    (D.divergence z).val = D.traceDerivs z.val.snd := rfl

theorem divergence_ae (z : D.H10Graph) :
    ⇑(D.divergence z).val =ᵐ[D.bulk] Gauss.weakDiv D z.val.snd :=
  D.traceDerivs_ae _

theorem divergence_eq_zero_iff (z : D.H10Graph) :
    D.divergence z = 0 ↔ z.val ∈ D.VGraph := by
  constructor
  · intro hz
    have h0 : D.traceDerivs z.val.snd = 0 := congrArg Subtype.val hz
    refine (D.mem_VGraph_iff _).mpr ⟨⟨?_,D.h10Graph_h10 z⟩,D.h10Graph_hasGrad z⟩
    apply (Gauss.solenoidal_iff D _ univ).mpr
    intro φ hφ _ _
    have h := D.h10Graph_ibp z hφ
    have he : (∫ x, φ x * D.traceDerivs z.val.snd x ∂D.bulk) = 0 := by
      apply integral_eq_zero_of_ae
      filter_upwards [Lp.coeFn_zero ℝ 2 D.bulk] with x hx
      rw [h0,hx,Pi.zero_apply,mul_zero]
    rwa [he,zero_add] at h
  · intro hz
    apply Subtype.ext
    apply Lp.ext
    exact (D.divergence_ae z).trans
      (((D.h10Graph_h10 z).zero_trace.weakDiv_zero (D.h10Graph_hasGrad z)
        (D.divFree_of_mem_H hz.2)).trans (Lp.coeFn_zero ℝ 2 D.bulk).symm)

theorem divergence_ker : D.divergence.ker = D.vToDirichlet.range := by
  ext z
  constructor
  · intro hz
    exact ⟨⟨z.val,(D.divergence_eq_zero_iff z).mp hz⟩,rfl⟩
  · rintro ⟨v,rfl⟩
    exact (D.divergence_eq_zero_iff _).mpr v.property

end NavierStokes.Domain
