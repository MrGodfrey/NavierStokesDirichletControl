module

public import NavierStokes.Spaces.EnlargeBulk
public import NavierStokes.Stokes.NormalSpace

/-! # Restriction commutes with spatial weak derivatives of every order -/

@[expose] public section

open Set Filter MeasureTheory
open scoped Distributions

noncomputable section

namespace NavierStokes.Domain.Enlargement

open High

variable {d : ℕ} {D : Domain d} {Γ : Set (Point d)} (h : D.Enlargement Γ)

def includeSpatial : 𝓓(D.region, ℝ) →L[ℝ] 𝓓(h.G.region, ℝ) := TestFunction.monoCLM ℝ

theorem includeSpatial_coe (φ : 𝓓(D.region, ℝ)) : ⇑(h.includeSpatial φ) = ⇑φ := by
  rw [includeSpatial,TestFunction.monoCLM_apply,ite_eq_left ⟨le_rfl,h.sub⟩]

theorem includeSpatial_partial (i : Fin d) (φ : 𝓓(D.region, ℝ)) :
    h.includeSpatial (D.testPartial i φ) = h.G.testPartial i (h.includeSpatial φ) := by
  apply TestFunction.ext
  intro x
  rw [h.includeSpatial_coe,testPartial,testPartial,TestFunction.lineDerivCLM_apply,
    TestFunction.lineDerivCLM_apply,h.includeSpatial_coe]

theorem word_restrict (u : h.G.Bulk ℝ) (l : List (Fin d)) (φ : 𝓓(D.region, ℝ)) :
    word (ofL2 D (h.restrict u)) l φ = word (ofL2 h.G u) l (h.includeSpatial φ) := by
  induction l generalizing φ with
  | nil =>
    change D.toDistribution (h.restrict u) φ = h.G.toDistribution u (h.includeSpatial φ)
    rw [distribution_ae_integral (h.restrict_ae u),
      distribution_ae_integral (u := u) EventuallyEq.rfl,h.includeSpatial_coe]
  | cons i l ih =>
    rw [word,word,deriv_apply,deriv_apply,ih,h.includeSpatial_partial]

theorem sobolev_restrict (k : ℕ) (z : h.G.sobolev k) :
    (fun l => h.restrict (z.val l)) ∈ D.sobolev k := by
  intro l
  ext φ
  have he := h.word_restrict (z.val l) [] φ
  rw [word,word] at he
  rw [he,h.word_restrict,h.G.sobolev_word k z]
  rfl

def restrictSobolev (k : ℕ) : h.G.sobolev k →L[ℝ] D.sobolev k :=
  let A : h.G.sobolev k →ₗ[ℝ] D.sobolev k := {
    toFun := fun z => ⟨_,h.sobolev_restrict k z⟩
    map_add' := fun z w => Subtype.ext (funext fun l => map_add h.restrict (z.val l) (w.val l))
    map_smul' := fun c z => Subtype.ext (funext fun l => map_smul h.restrict c (z.val l)) }
  A.mkContinuous 1 fun z => by
    rw [one_mul]
    change ‖fun l => h.restrict (z.val l)‖ ≤ ‖z.val‖
    exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun l =>
      (h.restrict_norm _).trans (norm_le_pi_norm z.val l)

theorem restrictSobolev_apply (k : ℕ) (z : h.G.sobolev k) (l : Words d k) :
    (h.restrictSobolev k z).val l = h.restrict (z.val l) := rfl

theorem restrictSobolev_norm (k : ℕ) (z : h.G.sobolev k) :
    ‖h.restrictSobolev k z‖ ≤ ‖z‖ := by
  change ‖(h.restrictSobolev k z).val‖ ≤ ‖z.val‖
  exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun l =>
    (h.restrict_norm _).trans (norm_le_pi_norm z.val l)

def restrictVector (k : ℕ) : h.G.vectorSobolev k →L[ℝ] D.vectorSobolev k :=
  ContinuousLinearMap.pi fun i => h.restrictSobolev k ∘L ContinuousLinearMap.proj i

theorem restrict_component (u : h.G.Velocity) (i : Fin d) :
    D.componentBulk i (h.restrict u) = h.restrict (h.G.componentBulk i u) := by
  apply Lp.ext
  filter_upwards [D.componentBulk_ae i (h.restrict u),h.restrict_ae u,
    h.restrict_ae (h.G.componentBulk i u),(h.G.componentBulk_ae i u).filter_mono
    (ae_mono h.bulk_le)] with x hx he hf hg
  rw [hx,he,hf,hg]

theorem restrictVector_apply (k : ℕ) (z : h.G.vectorSobolev k) :
    D.vectorSobolevEmbed k (h.restrictVector k z) = h.restrict (h.G.vectorSobolevEmbed k z) := by
  apply D.velocity_ext
  intro i
  rw [h.restrict_component,D.component_vectorSobolevEmbed,h.G.component_vectorSobolevEmbed]
  rfl

theorem restrictVector_norm (k : ℕ) (z : h.G.vectorSobolev k) :
    ‖h.restrictVector k z‖ ≤ ‖z‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i =>
    (h.restrictSobolev_norm k (z i)).trans (norm_le_pi_norm z i)

end NavierStokes.Domain.Enlargement
