module

public import NavierStokes.Potential.Transformed

/-!
# Pulling back a weak Neumann solution

Testing on inverse images of smooth functions suffices. The transformed
operator is invertible near zero, so smooth right hand sides give a smooth
orbit in the H¹ graph.
-/

@[expose] public section

namespace NavierStokes.Domain

noncomputable section

open Set MeasureTheory Filter
open scoped ContDiff Topology RealInnerProductSpace

variable {d : ℕ} {D : Domain d} {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

theorem scalarH1_ext {z w : D.ScalarH1} (he : z.val.fst = w.val.fst) : z = w := by
  have hg : D.HasGrad z.val.fst z.val.snd := z.property
  rw [he] at hg
  exact Subtype.ext (WithLp.ofLp_injective 2 (Prod.ext he (hg.unique w.property)))

theorem scalarH1_density [NeZero d] (v : D.ScalarH1) :
    ∃ z : ℕ → D.ScalarH1, Tendsto z atTop (𝓝 v) ∧ ∀ n, ∃ f, D.Represents (z n).val f := by
  have h : v.val ∈ closure (D.smoothJets ℝ : Set (D.Jet ℝ)) :=
    HasGrad.smooth_density (show D.HasGrad v.val.fst v.val.snd from v.property)
  obtain ⟨z,hz,ht⟩ := mem_closure_iff_seq_limit.mp h
  have hr : ∀ n, ∃ f, D.Represents (z n) f := fun n => by
    obtain ⟨f,hf,_⟩ := hz n
    exact ⟨f,hf⟩
  exact ⟨fun n => ⟨z n,(hr n).choose_spec.hasGrad⟩,tendsto_subtype_rng.mpr ht,hr⟩

namespace Motion

variable [NeZero d] (M : D.Motion P)

theorem pull_test {p : P} {A : D.Reparam} (ha : A.f = M.phi p)
    {v : D.ScalarH1} {f : Point d → ℝ} (hf : D.Represents v.val f) :
    ∃ w, pullH1 ha w = v := by
  obtain ⟨z,hz⟩ := TangentOperator.jet_exists D (hf.1.comp A.back)
  refine ⟨⟨z,hz.hasGrad⟩,scalarH1_ext (Lp.ext ?_)⟩
  refine (pull_represents ha hz).2.1.trans (EventuallyEq.trans ?_ hf.2.1.symm)
  exact ae_of_all _ fun x => congrArg f (A.left x)

theorem pull_ext {p : P} {A : D.Reparam} (ha : A.f = M.phi p)
    {F G : StrongDual ℝ D.ScalarH1} (h : ∀ u, F (pullH1 ha u) = G (pullH1 ha u)) :
    F = G := by
  ext v
  obtain ⟨z,ht,hz⟩ := scalarH1_density v
  apply tendsto_nhds_unique ((F.continuous.tendsto _).comp ht)
  refine ((G.continuous.tendsto _).comp ht).congr' (Eventually.of_forall fun n => ?_)
  obtain ⟨f,hf⟩ := hz n
  obtain ⟨u,hu⟩ := M.pull_test ha hf
  simp only [Function.comp_apply,← hu,h]

def transportLoad (p : P) (g : D.Bulk ℝ) : StrongDual ℝ D.ScalarH1 :=
  -((innerSL ℝ (M.weight p g)).comp D.scalarEmbed)

omit [NeZero d] in
theorem transportLoad_apply (p : P) (g : D.Bulk ℝ) (v : D.ScalarH1) :
    M.transportLoad p g v = -⟪M.weight p g,v.val.fst⟫ := rfl

omit [NeZero d] in
theorem transportLoad_smooth {g : P → D.Bulk ℝ} (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (fun p => M.transportLoad p (g p)) :=
  ((-((innerSL ℝ).bilinearComp (ContinuousLinearMap.id ℝ (D.Bulk ℝ))
    D.scalarEmbed)).contDiff.comp (M.smooth_weight.clm_apply hg))

theorem neumann_pull {p : P} {A : D.Reparam} (ha : A.f = M.phi p)
    (hj : ∀ x, 0 < M.J p x) (hi : (M.chain p).IsInvertible) (f : D.Bulk ℝ) :
    M.form p (pullH1 ha (D.neumann f)) = M.transportLoad p (A.pull (D.centered f)) := by
  apply M.pull_ext ha
  intro v
  rw [M.form_pull ha hj hi,D.neumannForm_apply,D.neumann_mass,zero_mul,add_zero,
    D.neumann_weak,M.transportLoad_apply,pullH1_fst,inner_change A ha hj]

theorem smooth_input {f : D.Bulk ℝ} {g : Point d → ℝ}
    (hg : ContDiff ℝ ∞ g) (he : ⇑(D.centered f) =ᵐ[D.bulk] g) :
    ∃ w : P → D.ScalarH1, ContDiffAt ℝ ∞ w 0 ∧
      ∀ᶠ p in 𝓝 0, ⇑(w p).val.fst =ᵐ[D.bulk] ⇑(D.neumann f).val.fst ∘ M.phi p := by
  have hs : ContDiff ℝ ∞ (Function.uncurry (fun p x => g (M.phi p x))) := hg.comp M.smooth
  let U := fun p => D.mulFamily hs p D.scalarOne
  have hu : ContDiff ℝ ∞ U := (D.mulFamily_smooth hs).clm_apply contDiff_const
  refine ⟨fun p => (M.form p).inverse (M.transportLoad p (U p)),
    M.inverse_smooth.clm_apply (M.transportLoad_smooth hu).contDiffAt,?_⟩
  filter_upwards [M.eventually_reparam,M.eventually_chain,M.eventually_form] with p hp hi ht
  obtain ⟨A,ha,hj⟩ := hp
  have he' : U p = A.pull (D.centered f) := by
    apply Lp.ext
    refine (D.mulFamily_ae hs p D.scalarOne).trans (EventuallyEq.trans ?_
      ((A.pull_ae _).trans (A.quasi.ae_eq_comp he)).symm)
    filter_upwards [D.scalarOne_ae] with x hx
    simp [hx,ha]
  rw [he',← M.neumann_pull ha hj hi,ht.inverse_apply_self,pullH1_fst,← ha]
  exact A.pull_ae _

end Motion
end
end NavierStokes.Domain
