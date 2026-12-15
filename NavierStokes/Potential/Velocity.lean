module

public import NavierStokes.Potential.Values

/-!
# Differentiating pullbacks without differentiating an L² representative

The Jacobian-weighted scalar pairing is constant. Testing its derivative
first on smooth functions and then on the full H¹ graph gives the generator.
-/

@[expose] public section

namespace NavierStokes.Domain.Motion

noncomputable section

open Set MeasureTheory Filter
open scoped ContDiff Topology RealInnerProductSpace Distributions

variable {d : ℕ} {D : Domain d} {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  (M : D.Motion P) {g : Point d → ℝ}

def density (hg : ContDiff ℝ ∞ g) (p : P) := M.weight p (D.family (M.smooth_value hg) p)

theorem density_smooth (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (M.density hg) :=
  M.smooth_weight.clm_apply (D.family_smooth _)

theorem family_zero (hg : ContDiff ℝ ∞ g) {b : D.Bulk ℝ} (hb : ⇑b =ᵐ[D.bulk] g) :
    D.family (M.smooth_value hg) 0 = b := by
  apply Lp.ext
  refine (D.family_ae _ _).trans (EventuallyEq.trans ?_ hb.symm)
  exact ae_of_all _ fun x => congrArg g (M.zero x)

theorem density_zero (hg : ContDiff ℝ ∞ g) {b : D.Bulk ℝ} (hb : ⇑b =ᵐ[D.bulk] g) :
    M.density hg 0 = b := by
  rw [density,M.weight_zero,M.family_zero hg hb]
  rfl

theorem density_constant (hg : ContDiff ℝ ∞ g) {b u : D.Bulk ℝ} (hb : ⇑b =ᵐ[D.bulk] g)
    {w : P → D.Bulk ℝ} (hw : ∀ᶠ p in 𝓝 0, ⇑(w p) =ᵐ[D.bulk] ⇑u ∘ M.phi p) :
    (fun p => ⟪M.density hg p,w p⟫) =ᶠ[𝓝 0] fun _ => ⟪b,u⟫ := by
  filter_upwards [M.eventually_reparam,hw] with p hp h
  obtain ⟨A,ha,hj⟩ := hp
  have he : D.family (M.smooth_value hg) p = A.pull b := by
    apply Lp.ext
    refine (D.family_ae _ _).trans (EventuallyEq.trans ?_
      ((A.pull_ae b).trans (A.quasi.ae_eq_comp hb)).symm)
    rw [ha]
    exact EventuallyEq.rfl
  have hu : w p = A.pull u := Lp.ext (h.trans (by rw [← ha]; exact (A.pull_ae _).symm))
  rw [density,he,hu,inner_change A ha hj b u]

theorem density_deriv (hg : ContDiff ℝ ∞ g) {b u : D.Bulk ℝ} (hb : ⇑b =ᵐ[D.bulk] g)
    {w : P → D.Bulk ℝ} (hw : ∀ᶠ p in 𝓝 0, ⇑(w p) =ᵐ[D.bulk] ⇑u ∘ M.phi p)
    (hd : DifferentiableAt ℝ w 0) (v : P) :
    ⟪fderiv ℝ (M.density hg) 0 v,u⟫ = -⟪b,fderiv ℝ w 0 v⟫ := by
  have h := (M.density_constant hg hb hw).fderiv_eq (𝕜 := ℝ)
  have he := congrArg (fun L : P →L[ℝ] ℝ => L v) h
  have h0 : w 0 = u := Lp.ext (by simpa [Function.comp_def,zero] using hw.self_of_nhds)
  change fderiv ℝ (fun p => ⟪M.density hg p,w p⟫) 0 v = fderiv ℝ (fun _ : P => ⟪b,u⟫) 0 v at he
  rw [fderiv_inner_apply ℝ ((M.density_smooth hg).differentiable (by simp) _) hd,
    M.density_zero hg hb,h0,fderiv_fun_const] at he
  exact eq_neg_of_add_eq_zero_left (show _ = (0:ℝ) by rw [add_comm];exact he)

variable [NeZero d]

theorem density_parts (hg : ContDiff ℝ ∞ g) {b : D.Bulk ℝ} (hb : ⇑b =ᵐ[D.bulk] g)
    (u : D.ScalarH1) (v : P) :
    ⟪fderiv ℝ (M.density hg) 0 v,u.val.fst⟫ = -⟪b,M.along v u⟫ := by
  have hc : IsClosed {z : D.ScalarH1 | ⟪fderiv ℝ (M.density hg) 0 v,z.val.fst⟫ =
      -⟪b,M.along v z⟫} :=
    isClosed_eq (continuous_const.inner (𝕜 := ℝ) D.scalarEmbed.continuous)
      (continuous_const.inner (𝕜 := ℝ) (M.along v).continuous).neg
  obtain ⟨z,ht,hz⟩ := scalarH1_density u
  refine hc.mem_of_tendsto ht (Eventually.of_forall fun n => ?_)
  obtain ⟨f,hf⟩ := hz n
  have he : ∀ᶠ p in 𝓝 0, ⇑(D.family (M.smooth_value hf.1) p) =ᵐ[D.bulk]
      ⇑(z n).val.fst ∘ M.phi p := by
    filter_upwards [M.eventually_reparam] with p hp
    obtain ⟨A,ha,_⟩ := hp
    refine (D.family_ae _ _).trans ?_
    simpa only [ha,Function.comp_def] using (A.quasi.ae_eq_comp hf.2.1).symm
  have h := M.density_deriv hg hb he ((D.family_smooth _).differentiable (by simp) _) v
  rw [M.along_deriv hf] at h
  exact h

theorem pull_deriv {u : D.ScalarH1} {w : P → D.Bulk ℝ}
    (hw : ∀ᶠ p in 𝓝 0, ⇑(w p) =ᵐ[D.bulk] ⇑u.val.fst ∘ M.phi p)
    (hd : DifferentiableAt ℝ w 0) (v : P) :
    fderiv ℝ w 0 v = M.along v u := by
  apply D.scalarTest_ext
  intro φ
  have hb := D.testScalar_ae φ
  have h := M.density_deriv φ.contDiff hb hw hd v
  rw [M.density_parts φ.contDiff hb u,neg_inj] at h
  exact (real_inner_comm _ _).trans (h.symm.trans (real_inner_comm _ _))

end
end NavierStokes.Domain.Motion
