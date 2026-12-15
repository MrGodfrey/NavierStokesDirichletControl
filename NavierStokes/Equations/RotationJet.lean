module

public import NavierStokes.Equations.RotationDomain
public import NavierStokes.Spaces.AreaAnnihilator

/-! Orthogonality in the jet norm and transport of homogeneous boundary data. -/

@[expose] public section

open Set MeasureTheory
open scoped RealInnerProductSpace Distributions ContDiff

namespace NavierStokes

noncomputable section

variable {d : ℕ} {D E : Domain d} {R : Point d ≃ₗᵢ[ℝ] Point d}

namespace Turns

variable (h : Turns D E R)

theorem contract {F : Type*} [AddCommMonoid F] [Module ℝ F]
    (R : Point d ≃ₗᵢ[ℝ] Point d) (f : Fin d → Fin d → F) :
    (∑ i, ∑ j, ∑ k, R (axis j) i • R (axis k) i • f j k) = ∑ j, f j j := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_comm]
  simp only [smul_smul,← Finset.sum_smul,orthogonal,ite_smul,zero_smul,one_smul]
  simp

def derivL : D.Derivs (Point d) →ₗ[ℝ] E.Derivs (Point d) where
  toFun g := WithLp.toLp 2 (fun i => ∑ j, R (axis j) i • h.velocity (g j))
  map_add' g f := by
    ext i : 1
    simp [smul_add,Finset.sum_add_distrib]
  map_smul' c g := by
    ext i : 1
    simp [Finset.smul_sum,smul_comm c]

theorem derivL_apply (g : D.Derivs (Point d)) (i : Fin d) :
    h.derivL g i = ∑ j, R (axis j) i • h.velocity (g j) := rfl

def deriv : D.Derivs (Point d) →ₗᵢ[ℝ] E.Derivs (Point d) where
  toLinearMap := h.derivL
  norm_map' g := by
    change ‖h.derivL g‖ = ‖g‖
    rw [← Real.sqrt_sq (norm_nonneg (h.derivL g)),← Real.sqrt_sq (norm_nonneg g),
      ← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,PiLp.inner_apply,PiLp.inner_apply]
    congr 1
    simp only [derivL_apply,sum_inner,inner_sum,real_inner_smul_left,real_inner_smul_right,
      h.velocity.inner_map_map]
    simpa only [smul_eq_mul] using contract R (fun j k => ⟪g k,g j⟫)

def jet (z : D.Jet (Point d)) : E.Jet (Point d) :=
  WithLp.toLp 2 (h.velocity z.fst,h.deriv z.snd)

theorem jet_continuous : Continuous h.jet := by
  unfold jet
  fun_prop

theorem jet_represents {z : D.Jet (Point d)} {f : Point d → Point d} (hz : D.Represents z f) :
    E.Represents (h.jet z) (R ∘ f ∘ R.symm) := by
  refine ⟨R.contDiff.comp (hz.1.comp R.symm.contDiff),?_,?_⟩
  · filter_upwards [h.velocity_ae z.fst,h.symm.measure.quasiMeasurePreserving.ae hz.2.1]
      with x hx he
    exact hx.trans (congrArg R he)
  intro i
  change ⇑(∑ j, R (axis j) i • h.velocity (z.snd j)) =ᵐ[E.bulk] _
  filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun j => R (axis j) i • h.velocity (z.snd j)),
    ae_all_iff.mpr (fun j => Lp.coeFn_smul (R (axis j) i) (h.velocity (z.snd j))),
    ae_all_iff.mpr (fun j => h.velocity_ae (z.snd j)),
    h.symm.measure.quasiMeasurePreserving.ae (ae_all_iff.mpr hz.2.2)] with y hs hc hv hg
  rw [hs,Finset.sum_apply]
  have hd := R.hasFDerivAt.comp y
    ((hz.1.differentiable (by simp) (R.symm y)).hasFDerivAt.comp y R.symm.hasFDerivAt)
  rw [hd.fderiv]
  change (∑ j, (R (axis j) i • h.velocity (z.snd j)) y) =
    R (fderiv ℝ f (R.symm y) (R.symm (axis i)))
  conv_rhs => rw [← Domain.sum_axis (R.symm (axis i)),map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [hc j,Pi.smul_apply,hv j,hg j,transpose,map_smul,map_smul]

theorem jet_compact {z : D.Jet (Point d)} (hz : z ∈ D.compactJets (Point d)) :
    h.jet z ∈ E.compactJets (Point d) := by
  obtain ⟨f,hf,hc,hs⟩ := hz
  refine ⟨_,h.jet_represents hf,?_,?_⟩
  · exact (hc.comp_homeomorph R.symm.toHomeomorph).comp_left (map_zero R)
  · have he : tsupport (R ∘ f ∘ R.symm) ⊆ tsupport (f ∘ R.symm.toHomeomorph) := by
      apply closure_mono
      exact fun x hx hf' => hx ((congrArg R hf').trans (map_zero R))
    rw [tsupport_comp_eq_preimage] at he
    rw [h.carrier]
    exact he.trans (preimage_mono hs)

theorem dirichlet {u : D.Velocity} {g : D.Derivs (Point d)} (hu : D.H10 u)
    (hg : D.HasGrad u g) :
    E.HasGrad (h.velocity u) (h.deriv g) ∧ E.H10 (h.velocity u) := by
  obtain ⟨g',hg',hz⟩ := hu
  obtain rfl := hg'.unique hg
  have he : h.jet (WithLp.toLp 2 (u,g')) ∈ closure (E.compactJets (Point d)) := by
    refine closure_mono ?_ (mem_closure_image h.jet_continuous.continuousAt hz)
    rintro _ ⟨z,hz',rfl⟩
    exact h.jet_compact hz'
  have hs : E.compactJets (Point d) ⊆ (E.gradientGraph (Point d) : Set (E.Jet (Point d))) := by
    rintro z ⟨f,hf,_⟩
    exact hf.hasGrad
  have H : h.jet (WithLp.toLp 2 (u,g')) ∈ E.gradientGraph (Point d) :=
    closure_minimal hs (E.gradientGraph_isClosed (Point d)) he
  exact ⟨H,h.deriv g',H,he⟩

theorem velocity_image (u : D.Velocity) :
    ∀ᵐ x ∂D.bulk, h.velocity u (R x) = R (u x) := by
  filter_upwards [h.measure.quasiMeasurePreserving.ae (h.velocity_ae u)] with x hx
  simpa using hx

theorem velocity_H {u : D.Velocity} (hu : u ∈ D.H) : h.velocity u ∈ E.H := by
  apply (Domain.Gauss.solenoidal_iff E _ univ).mpr
  intro φ hφ hc _
  rw [← h.measure.integral_comp R.toHomeomorph.measurableEmbedding]
  refine (integral_congr_ae ?_).trans ((Domain.Gauss.solenoidal_iff D _ univ).mp hu
    (φ ∘ R) (hφ.comp R.contDiff) (hc.comp_homeomorph R.toHomeomorph) (subset_univ _))
  filter_upwards [h.velocity_image u] with x hx
  rw [hx,inner_gradient_left,inner_gradient_left,
    ((hφ.differentiable (by simp) (R x)).hasFDerivAt.comp x R.hasFDerivAt).fderiv]
  rfl

theorem velocity_V {u : D.Velocity} (hu : u ∈ D.V) : h.velocity u ∈ E.V := by
  obtain ⟨g,hg,_⟩ := hu.2
  exact ⟨h.velocity_H hu.1,(h.dirichlet hu.2 hg).2⟩

end Turns
end
end NavierStokes
