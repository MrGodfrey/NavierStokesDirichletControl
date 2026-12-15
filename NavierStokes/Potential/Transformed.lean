module

public import NavierStokes.Potential.Chain

/-!
# Smooth inverse of the transported variational problem near the identity
-/

@[expose] public section

namespace NavierStokes.Domain

noncomputable section

open Set MeasureTheory Filter
open scoped ContDiff Topology RealInnerProductSpace

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

theorem smooth_bilinearComp {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (B : Z →L[ℝ] Z →L[ℝ] ℝ) {F : P → X →L[ℝ] Z} {G : P → Y →L[ℝ] Z}
    (hF : ContDiffAt ℝ ∞ F 0) (hG : ContDiffAt ℝ ∞ G 0) :
    ContDiffAt ℝ ∞ (fun p => B.bilinearComp (F p) (G p)) 0 := by
  let L := (ContinuousLinearMap.compL ℝ Y Z ℝ).flip
  exact (L.contDiff.contDiffAt.comp _ hG).clm_comp
    ((contDiffAt_const (c := B)).clm_comp hF)

namespace Motion

variable {d : ℕ} {D : Domain d} (M : D.Motion P)

theorem chain_invertible : (M.chain 0).IsInvertible := by
  rw [M.chain_zero]
  exact ⟨ContinuousLinearEquiv.refl ℝ _,rfl⟩

theorem eventually_chain : ∀ᶠ p in 𝓝 (0 : P), (M.chain p).IsInvertible :=
  (M.chain_smooth.continuous.tendsto 0).eventually M.chain_invertible.eventually_nhds

def gradient (p : P) : D.ScalarH1 →L[ℝ] D.Derivs ℝ :=
  (M.chain p).inverse ∘L D.scalarDeriv

def mass (p : P) : D.ScalarH1 →L[ℝ] ℝ :=
  D.scalarMass ∘L M.weight p ∘L D.scalarEmbed

/-- Keep instance search on iterated duals local to the graph. -/
scoped instance scalarGroup (D : Domain d) : NormedAddCommGroup D.ScalarH1 := inferInstance
scoped instance scalarSpace (D : Domain d) : NormedSpace ℝ D.ScalarH1 := inferInstance
scoped instance dualGroup (D : Domain d) : NormedAddCommGroup (D.ScalarH1 →L[ℝ] ℝ) := inferInstance
scoped instance dualSpace (D : Domain d) : NormedSpace ℝ (D.ScalarH1 →L[ℝ] ℝ) := inferInstance

def form (p : P) : D.ScalarH1 →L[ℝ] (D.ScalarH1 →L[ℝ] ℝ) :=
  (innerSL ℝ).bilinearComp (D.diagonal (M.weight p) ∘L M.gradient p) (M.gradient p) +
    (innerSL ℝ).bilinearComp (M.mass p) (M.mass p)

theorem gradient_smooth : ContDiffAt ℝ ∞ M.gradient 0 :=
  (M.chain_invertible.contDiffAt_map_inverse.comp 0 M.chain_smooth.contDiffAt).clm_comp
    contDiffAt_const

theorem mass_smooth : ContDiff ℝ ∞ M.mass :=
  contDiff_const.clm_comp (M.smooth_weight.clm_comp contDiff_const)



theorem form_smooth : ContDiffAt ℝ ∞ M.form 0 :=
  (smooth_bilinearComp (innerSL ℝ)
    ((D.diagonal_smooth.comp M.smooth_weight).contDiffAt.clm_comp M.gradient_smooth)
    M.gradient_smooth).add
      (smooth_bilinearComp (innerSL ℝ) M.mass_smooth.contDiffAt M.mass_smooth.contDiffAt)

theorem form_zero : M.form 0 = D.neumannForm := by
  unfold form gradient mass
  rw [M.weight_zero,D.diagonal_identity,M.chain_zero,ContinuousLinearMap.inverse_id]
  rfl

variable [NeZero d]

theorem form_invertible : (M.form 0).IsInvertible := by
  rw [M.form_zero]
  refine ⟨D.neumannEquiv,?_⟩
  ext u v
  exact D.neumannEquiv_apply u v

theorem eventually_form : ∀ᶠ p in 𝓝 (0 : P), (M.form p).IsInvertible :=
  M.form_smooth.continuousAt.eventually M.form_invertible.eventually_nhds

theorem inverse_smooth : ContDiffAt ℝ ∞ (fun p => (M.form p).inverse) 0 :=
  M.form_invertible.contDiffAt_map_inverse.comp 0 M.form_smooth

theorem gradient_pull {p : P} {A : D.Reparam} (ha : A.f = M.phi p)
    (hi : (M.chain p).IsInvertible) (u : D.ScalarH1) :
    M.gradient p (pullH1 ha u) = D.diagonal A.pull u.val.snd :=
  hi.inverse_apply_self _

theorem mass_pull {p : P} {A : D.Reparam} (ha : A.f = M.phi p)
    (hj : ∀ x, 0 < M.J p x) (u : D.ScalarH1) :
    M.mass p (pullH1 ha u) = D.scalarMass u.val.fst := by
  change D.scalarMass (M.weight p (A.pull u.val.fst)) = _
  rw [scalarMass_eq,scalarMass_eq,integral_change A ha hj (⇑u.val.fst)]
  apply integral_congr_ae
  filter_upwards [D.mulFamily_ae M.smooth_J p (A.pull u.val.fst),A.pull_ae u.val.fst]
    with x hx hy
  rw [weight,hx,hy]
  rfl

theorem form_pull {p : P} {A : D.Reparam} (ha : A.f = M.phi p)
    (hj : ∀ x, 0 < M.J p x) (hi : (M.chain p).IsInvertible) (u v : D.ScalarH1) :
    M.form p (pullH1 ha u) (pullH1 ha v) = D.neumannForm u v := by
  change ⟪D.diagonal (M.weight p) (M.gradient p (pullH1 ha u)),M.gradient p (pullH1 ha v)⟫ +
    ⟪M.mass p (pullH1 ha u),M.mass p (pullH1 ha v)⟫ = _
  rw [M.gradient_pull ha hi,M.gradient_pull ha hi,M.mass_pull ha hj,M.mass_pull ha hj,
    D.neumannForm_apply,Real.inner_apply]
  congr 1
  rw [PiLp.inner_apply,PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro i _
  simp only [diagonal_apply]
  exact (inner_change A ha hj _ _).symm

end Motion
end
end NavierStokes.Domain
