module

public import NavierStokes.Potential.Jacobian

/-!
# Chain-rule matrices acting on tuples of scalar L² functions
-/

@[expose] public section

namespace NavierStokes.Domain

noncomputable section

open Set MeasureTheory Filter
open scoped ContDiff Topology RealInnerProductSpace

variable {d : ℕ} (D : Domain d)

def projD (i : Fin d) : D.Derivs ℝ →L[ℝ] D.Bulk ℝ :=
  PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin d => D.Bulk ℝ) i

def inclD (i : Fin d) : D.Bulk ℝ →L[ℝ] D.Derivs ℝ :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => D.Bulk ℝ)).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.pi fun j => if i = j then ContinuousLinearMap.id ℝ _ else 0

theorem proj_inclD (i j : Fin d) (v : D.Bulk ℝ) :
    D.projD i (D.inclD j v) = if j = i then v else 0 := by
  change (if j = i then ContinuousLinearMap.id ℝ (D.Bulk ℝ) else 0) v = _
  split <;> rfl

def diagonal (L : D.Bulk ℝ →L[ℝ] D.Bulk ℝ) : D.Derivs ℝ →L[ℝ] D.Derivs ℝ :=
  ∑ i, D.inclD i ∘L L ∘L D.projD i

theorem diagonal_apply (L : D.Bulk ℝ →L[ℝ] D.Bulk ℝ) (v : D.Derivs ℝ) (i : Fin d) :
    (D.diagonal L v) i = L (v i) := by
  change D.projD i (D.diagonal L v) = _
  simp only [diagonal,sum_apply,map_sum,ContinuousLinearMap.comp_apply,proj_inclD]
  simp [projD]

theorem diagonal_smooth : ContDiff ℝ ∞ D.diagonal :=
  ContDiff.sum (f := fun i L => D.inclD i ∘L L ∘L D.projD i)
    fun _ _ => contDiff_const.clm_comp (contDiff_id.clm_comp contDiff_const)

theorem diagonal_identity : D.diagonal (ContinuousLinearMap.id ℝ _) = ContinuousLinearMap.id ℝ _ := by
  ext u : 1
  exact PiLp.ext (fun i => D.diagonal_apply _ u i)

variable {D} {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

namespace Motion

variable (M : D.Motion P)

def chain (p : P) : D.Derivs ℝ →L[ℝ] D.Derivs ℝ :=
  ∑ i, D.inclD i ∘L (∑ j, D.mulFamily (M.smooth_entry i j) p ∘L D.projD j)

theorem chain_smooth : ContDiff ℝ ∞ M.chain := by
  unfold chain
  apply ContDiff.sum
  intro i _
  refine contDiff_const.clm_comp (ContDiff.sum fun j _ => ?_)
  exact (D.mulFamily_smooth (M.smooth_entry i j)).clm_comp contDiff_const

theorem chain_apply (p : P) (g : D.Derivs ℝ) (i : Fin d) :
    M.chain p g i = ∑ j, D.mulFamily (M.smooth_entry i j) p (g j) := by
  change D.projD i (M.chain p g) = _
  simp only [chain,sum_apply,map_sum,ContinuousLinearMap.comp_apply,proj_inclD]
  simp [projD]

theorem chain_ae (p : P) (g : D.Derivs ℝ) (i : Fin d) :
    ⇑(M.chain p g i) =ᵐ[D.bulk] fun x => ∑ j, M.entry i j p x * g j x := by
  rw [chain_apply]
  refine (Lp.coeFn_finsetSum _ _).trans ?_
  filter_upwards [ae_all_iff.mpr (fun j => D.mulFamily_ae (M.smooth_entry i j) p (g j))]
    with x hx
  simp only [Finset.sum_apply,hx]

theorem chain_zero : M.chain 0 = ContinuousLinearMap.id ℝ _ := by
  ext g : 1
  refine PiLp.ext fun i => Lp.ext ((M.chain_ae 0 g i).trans ?_)
  filter_upwards with x
  simp [entry_zero,ite_mul]

theorem chain_pull {p : P} {A : D.Reparam} (ha : A.f = M.phi p)
    {z : D.Jet ℝ} {f : Point d → ℝ} (hf : D.Represents z f) (i : Fin d) :
    ⇑(M.chain p (D.diagonal A.pull z.snd) i) =ᵐ[D.bulk]
      fun x => fderiv ℝ (f ∘ A.f) x (axis i) := by
  refine (M.chain_ae _ _ _).trans ?_
  have h (j : Fin d) : ⇑((D.diagonal A.pull z.snd) j) =ᵐ[D.bulk]
      fun x => fderiv ℝ f (A.f x) (axis j) := by
    rw [diagonal_apply]
    exact (A.pull_ae _).trans (A.quasi.ae_eq_comp (hf.2.2 j))
  filter_upwards [ae_all_iff.mpr h] with x hx
  rw [fderiv_comp x (hf.1.differentiable (by simp) _) (A.smooth.differentiable (by simp) x),
    ContinuousLinearMap.comp_apply]
  conv_rhs => rw [← sum_axis (fderiv ℝ A.f x (axis i)),map_sum]
  simp only [hx,entry,ha,map_smul,smul_eq_mul]

def pullJet (p : P) (A : D.Reparam) : D.Jet ℝ →L[ℝ] D.Jet ℝ :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ (D.Bulk ℝ) (D.Derivs ℝ)).symm.toContinuousLinearMap ∘L
    ((A.pull ∘L WithLp.fstL 2 ℝ (D.Bulk ℝ) (D.Derivs ℝ)).prod
      (M.chain p ∘L D.diagonal A.pull ∘L WithLp.sndL 2 ℝ (D.Bulk ℝ) (D.Derivs ℝ)))

variable {M} {p : P} {A : D.Reparam} (ha : A.f = M.phi p)

include ha in
theorem pull_represents {z : D.Jet ℝ} {f : Point d → ℝ} (hf : D.Represents z f) :
    D.Represents (M.pullJet p A z) (f ∘ A.f) :=
  ⟨hf.1.comp A.smooth,(A.pull_ae _).trans (A.quasi.ae_eq_comp hf.2.1),M.chain_pull ha hf⟩

variable [NeZero d]

include ha in
theorem pull_mem (z : D.ScalarH1) : M.pullJet p A z.val ∈ D.gradientGraph ℝ := by
  have hz : z.val ∈ closure (D.smoothJets ℝ : Set (D.Jet ℝ)) := by
    rw [D.closure_smoothJets]
    exact z.property
  refine closure_minimal ?_ ((D.gradientGraph_isClosed ℝ).preimage
    (M.pullJet p A).continuous) hz
  rintro w ⟨f,hf,_⟩
  exact (pull_represents ha hf).hasGrad

def pullH1 (ha : A.f = M.phi p) : D.ScalarH1 →L[ℝ] D.ScalarH1 :=
  (M.pullJet p A ∘L (D.gradientGraph ℝ).subtypeL).codRestrict _ (pull_mem ha)

theorem pullH1_fst (ha : A.f = M.phi p) (z : D.ScalarH1) :
    (pullH1 ha z).val.fst = A.pull z.val.fst := rfl

theorem pullH1_snd (ha : A.f = M.phi p) (z : D.ScalarH1) :
    (pullH1 ha z).val.snd = M.chain p (D.diagonal A.pull z.val.snd) := rfl

end Motion
end
end NavierStokes.Domain
