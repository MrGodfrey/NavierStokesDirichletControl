module

public import NavierStokes.Spaces.HighPressure
public import NavierStokes.Potential.Orbit

/-! # The infinitesimal generator of the pullback action on L² pressure -/

@[expose] public section

open Set MeasureTheory Filter
open scoped ContDiff Topology RealInnerProductSpace Distributions

noncomputable section

namespace NavierStokes.Domain

open High

variable {d : ℕ} {D : Domain d} {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

theorem High.act_test (a : High.Field d) (p : D.Bulk ℝ) (φ : 𝓓(D.region, ℝ)) :
    act a (ofL2 D p) φ = -⟪p,D.testScalar (∑ i, D.testPartial i (testMul (a i) φ))⟫ := by
  simp only [act,LinearMap.sum_apply,mul_apply,deriv_apply,ofL2_apply,
    testScalar_inner,map_sum,Finset.sum_neg_distrib]

/-- A smooth orbit in L² alone, without any assumed weak derivative of the pressure. -/
def SmoothPressureOrbit (p : D.Bulk ℝ) : Prop :=
  ∀ {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] (M : D.Motion P),
    ∃ w : P → D.Bulk ℝ, ContDiffAt ℝ ∞ w 0 ∧
      ∀ᶠ s in 𝓝 0, ⇑(w s) =ᵐ[D.bulk] ⇑p ∘ M.phi s

variable [NeZero d]

namespace Motion

variable (M : D.Motion P) (v : P) (a : High.Field d)
  (he : ∀ x ∈ D.carrier, M.velocity v x = High.vector a x)
include he

theorem density_test (φ : 𝓓(D.region, ℝ)) :
    fderiv ℝ (M.density φ.contDiff) 0 v =
      D.testScalar (∑ i, D.testPartial i (testMul (a i) φ)) := by
  apply D.scalarTest_ext
  intro ψ
  let u := D.testScalarJet ψ
  have h := congrArg (fun T : Dist D => T φ) (act_ofH1 a u (M.along_tangent v u he))
  rw [act_test,ofL2_apply,← D.testScalar_inner] at h
  change ⟪_,u.val.fst⟫ = ⟪_,u.val.fst⟫
  rw [M.density_parts φ.contDiff (D.testScalar_ae φ) u,
    real_inner_comm (M.along v u),← h,neg_neg,real_inner_comm]

theorem pressure_along (p q : D.Bulk ℝ)
    (h : ∀ φ : 𝓓(D.region, ℝ), ⟪fderiv ℝ (M.density φ.contDiff) 0 v,p⟫ =
      -⟪D.testScalar φ,q⟫) :
    act a (ofL2 D p) = ofL2 D q := by
  ext φ
  rw [act_test,← M.density_test v a he,real_inner_comm,h,neg_neg,real_inner_comm,
    D.testScalar_inner,ofL2_apply]

end Motion

theorem SmoothPressureOrbit.along {p : D.Bulk ℝ} (hp : D.SmoothPressureOrbit p)
    (M : D.Motion P) (v : P) (a : High.Field d)
    (he : ∀ x ∈ D.carrier, M.velocity v x = High.vector a x) :
    ∃ z : D.Bulk ℝ, act a (ofL2 D p) = ofL2 D z ∧ D.SmoothPressureOrbit z := by
  obtain ⟨w,hw,he'⟩ := hp M
  let z := fderiv ℝ w 0 v
  refine ⟨z,M.pressure_along v a he p z (fun φ => M.density_deriv φ.contDiff
    (D.testScalar_ae φ) he' (hw.differentiableAt (by simp)) v),?_⟩
  intro Q _ _ N
  obtain ⟨W,hW,hE⟩ := hp (M.after N)
  let Z (q : Q) := fderiv ℝ (fun s => W (q,s)) 0 v
  have hs : ContDiffAt ℝ ∞ Z 0 :=
    (hW.fderiv (f := fun q s => W (q,s)) (g := fun _ => 0) contDiffAt_const
      (by simp : ∞ + 1 ≤ ∞)).clm_apply contDiffAt_const
  refine ⟨Z,hs,?_⟩
  have heq : ∀ᶠ q in 𝓝 (0 : Q), ∀ᶠ s in 𝓝 (0 : P),
      ⇑(W (q,s)) =ᵐ[D.bulk] ⇑p ∘ M.phi s ∘ N.phi q := by
    rw [show (0 : Q × P) = (0,0) from rfl,nhds_prod_eq] at hE
    exact hE.curry
  filter_upwards [heq,N.eventually_reparam] with q hq hn
  obtain ⟨A,ha,_⟩ := hn
  have eq : (fun s => W (q,s)) =ᶠ[𝓝 0] A.pull ∘ w := by
    filter_upwards [he',hq] with s hew heW
    apply Lp.ext
    exact heW.trans (EventuallyEq.trans (by rw [ha];exact EventuallyEq.rfl)
      ((A.pull_ae _).trans (A.quasi.ae_eq_comp hew)).symm)
  have hz : Z q = A.pull z := congrArg (fun L : P →L[ℝ] D.Bulk ℝ => L v)
    ((eq.fderiv_eq (𝕜 := ℝ)).trans (A.pull.hasFDerivAt.comp 0
      (hw.differentiableAt (by simp)).hasFDerivAt).fderiv)
  rw [hz,← ha]
  exact A.pull_ae _

theorem SmoothPressureOrbit.pGrad {p : D.Bulk ℝ} (hp : D.SmoothPressureOrbit p) (n : ℕ) :
    PGrad n (ofL2 D p) := by
  induction n generalizing p with
  | zero => exact reg_ofL2 _
  | succ n ih =>
    refine ⟨reg_ofL2 _,fun a ha => ?_⟩
    obtain ⟨M,v,hv⟩ := D.exists_motion (vector_smooth a) ha.inner
    obtain ⟨z,hz,ho⟩ := hp.along M.motion v a hv
    rw [hz]
    exact ih ho

end NavierStokes.Domain
