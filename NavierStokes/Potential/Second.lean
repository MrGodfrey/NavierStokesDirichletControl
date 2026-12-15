module

public import NavierStokes.Potential.Regularity

/-!
# Tangent derivatives of solutions with square integrable forcing

For smooth data, differentiate the variational equation and move the derivative
of the transported load onto the test function. Both sides now act continuously
on L², so the identity extends to all data by testing.
-/

@[expose] public section

namespace NavierStokes.Domain

noncomputable section

open Set MeasureTheory Filter
open scoped ContDiff Topology RealInnerProductSpace

variable {d : ℕ} [NeZero d] {D : Domain d} {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

omit [NeZero d] in
private theorem diff_eq {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {A : P → E →L[ℝ] F} {w : P → E} {B : G →L[ℝ] F} {b : P → G}
    (ha : DifferentiableAt ℝ A 0) (hw : DifferentiableAt ℝ w 0)
    (hb : DifferentiableAt ℝ b 0) (h : (fun p => A p (w p)) =ᶠ[𝓝 0] B ∘ b) (v : P)
    {A₀ : E →L[ℝ] F} {w₀ : E} (hA : A 0 = A₀) (hw₀ : w 0 = w₀) :
    A₀ (fderiv ℝ w 0 v) + fderiv ℝ A 0 v w₀ = B (fderiv ℝ b 0 v) := by
  have he := h.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_clm_apply ha hw, (B.hasFDerivAt.comp 0 hb.hasFDerivAt).fderiv] at he
  rw [← hA,← hw₀]
  exact DFunLike.congr_fun he v

namespace Motion

variable (M : D.Motion P) {g : Point d → ℝ} {f : D.Bulk ℝ}

def differentiated (v : P) : D.Bulk ℝ →L[ℝ] D.ScalarH1 :=
  D.solveLoad ∘L (((innerSL ℝ).bilinearComp D.centered (M.along v) : D.Bulk ℝ →L[ℝ] (D.ScalarH1 →L[ℝ] ℝ)) -
      (fderiv ℝ M.form 0 v) ∘L D.neumann)

def load (D : Domain d) : D.Bulk ℝ →L[ℝ] (D.ScalarH1 →L[ℝ] ℝ) :=
  -((innerSL ℝ).bilinearComp (ContinuousLinearMap.id ℝ (D.Bulk ℝ)) D.scalarEmbed)

theorem load_pull (hg : ContDiff ℝ ∞ g) (hb : ⇑(D.centered f) =ᵐ[D.bulk] g)
    {w : P → D.ScalarH1}
    (he : ∀ᶠ p in 𝓝 0, ⇑(w p).val.fst =ᵐ[D.bulk] ⇑(D.neumann f).val.fst ∘ M.phi p) :
    (fun p => M.form p (w p)) =ᶠ[𝓝 0] load D ∘ M.density hg := by
  filter_upwards [M.eventually_reparam,M.eventually_chain,he] with p hp hi hw
  obtain ⟨A,ha,hj⟩ := hp
  have he' : D.family (M.smooth_value hg) p = A.pull (D.centered f) := by
    apply Lp.ext
    refine (D.family_ae _ _).trans (EventuallyEq.trans ?_
      ((A.pull_ae _).trans (A.quasi.ae_eq_comp hb)).symm)
    rw [ha]
    exact EventuallyEq.rfl
  have hw' : w p = pullH1 ha (D.neumann f) := by
    apply scalarH1_ext
    rw [pullH1_fst]
    apply Lp.ext
    rw [← ha] at hw
    exact hw.trans (A.pull_ae _).symm
  rw [hw',M.neumann_pull ha hj hi,Function.comp_apply,density,he']
  rfl

theorem differentiate_load (hg : ContDiff ℝ ∞ g) (hb : ⇑(D.centered f) =ᵐ[D.bulk] g)
    {w : P → D.ScalarH1}
    (he : ∀ᶠ p in 𝓝 0, ⇑(w p).val.fst =ᵐ[D.bulk] ⇑(D.neumann f).val.fst ∘ M.phi p)
    (hw : DifferentiableAt ℝ w 0) (v : P) :
    fderiv ℝ w 0 v = M.differentiated v f := by
  have h0 : w 0 = D.neumann f :=
    scalarH1_ext (Lp.ext (by simpa [Function.comp_def,zero] using he.self_of_nhds))
  have h := diff_eq (M.form_smooth.differentiableAt (by simp)) hw
    ((M.density_smooth hg).differentiable (by simp) 0) (M.load_pull hg hb he) v M.form_zero h0
  apply D.solveLoad_unique
  intro z
  change D.neumannForm (fderiv ℝ w 0 v) z =
    ⟪D.centered f,M.along v z⟫ - fderiv ℝ M.form 0 v (D.neumann f) z
  rw [eq_sub_iff_add_eq]
  have hz := DFunLike.congr_fun h z
  change D.neumannForm (fderiv ℝ w 0 v) z + fderiv ℝ M.form 0 v (D.neumann f) z =
    -⟪fderiv ℝ (M.density hg) 0 v,z.val.fst⟫ at hz
  rw [hz,M.density_parts hg hb,neg_neg]

theorem differentiated_smooth (hg : ContDiff ℝ ∞ g) (hb : ⇑(D.centered f) =ᵐ[D.bulk] g)
    (v : P) : (M.differentiated v f).val.fst = M.along v (D.neumann f) := by
  obtain ⟨w,hw,he⟩ := M.smooth_input hg hb
  have hd := hw.differentiableAt (by simp)
  have h := D.scalarEmbed.hasFDerivAt.comp 0 hd.hasFDerivAt
  have h' := M.pull_deriv (w := D.scalarEmbed ∘ w) (u := D.neumann f) he h.differentiableAt v
  rw [h.fderiv] at h'
  rw [← M.differentiate_load hg hb he hd v]
  exact h'

theorem differentiated_fst (v : P) (f : D.Bulk ℝ) :
    (M.differentiated v f).val.fst = M.along v (D.neumann f) := by
  apply D.scalarTest_ext
  intro φ
  rw [real_inner_comm,real_inner_comm (D.testScalar φ) _]
  let l : StrongDual ℝ (D.Bulk ℝ) := innerSL ℝ (D.testScalar φ)
  suffices h : l ∘L D.scalarEmbed ∘L M.differentiated v = l ∘L M.along v ∘L D.neumann from
    DFunLike.congr_fun h f
  apply D.scalarFunctional_ext
  intro ψ
  apply congrArg l
  let c := (∫ x, D.testScalar ψ x ∂D.bulk) / volume.real D.carrier
  apply M.differentiated_smooth (g := fun x => ψ x - c) (ψ.contDiff.sub contDiff_const)
  refine (D.centered_ae _).trans ?_
  filter_upwards [D.testScalar_ae ψ] with x hx
  simp [hx,c]

end Motion

variable (D : Domain d)

theorem neumann_tangent (f : D.Bulk ℝ) : D.TGrad 1 (D.neumann f) := by
  intro X hs ht
  obtain ⟨M,v,hv⟩ := D.exists_motion hs ht
  refine ⟨M.motion.differentiated v f,?_,trivial⟩
  rw [M.motion.differentiated_fst]
  exact M.motion.along_tangent v _ hv

theorem neumann_hasTwoGrad (f : D.Bulk ℝ) : D.HasTwoGrad (D.neumann f) :=
  neumann_hasTwoGrad_of_tGrad (D.neumann_tangent f)

theorem neumann_h2 (f : D.Bulk ℝ) (i : Fin d) : D.H1 ((D.neumann f).val.snd i) := by
  obtain ⟨z,hz⟩ := D.neumann_hasTwoGrad f i
  rw [← hz]
  exact ⟨z.val.snd,z.property⟩

end
end NavierStokes.Domain
