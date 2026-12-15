module

public import NavierStokes.Potential.Velocity
public import NavierStokes.Potential.WallTangent

/-!
# Stability of smooth H¹ orbits under tangential differentiation

Taking a product of parameter spaces permits differentiation of arbitrary
ordered words of tangent vector fields.
-/

@[expose] public section

namespace NavierStokes.Domain

noncomputable section

open Set MeasureTheory Filter
open scoped ContDiff Topology RealInnerProductSpace

variable {d : ℕ} {D : Domain d} {P Q : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q]

namespace Motion

def after (M : D.Motion P) (N : D.Motion Q) : D.Motion (Q × P) where
  phi p x := M.phi p.2 (N.phi p.1 x)
  smooth := M.smooth.comp ((contDiff_snd.comp contDiff_fst).prodMk
    (N.smooth.comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)))
  zero x := (M.zero _).trans (N.zero x)
  regular := by
    filter_upwards [(continuous_snd.tendsto (0 : Q × P)).eventually M.regular,
      (continuous_fst.tendsto (0 : Q × P)).eventually N.regular] with p hm hn
    obtain ⟨bm,im,jm,dm⟩ := hm
    obtain ⟨bn,ine,jn,dn⟩ := hn
    change _ ∧ ContDiff ℝ ∞ (Function.invFun (M.phi p.2 ∘ N.phi p.1)) ∧
      (∀ y, 0 < (fderiv ℝ (M.phi p.2 ∘ N.phi p.1) y).det) ∧ _
    refine ⟨bm.comp bn,?_,fun y => ?_,dm.comp dn⟩
    · have he : Function.invFun (M.phi p.2 ∘ N.phi p.1) =
          Function.invFun (N.phi p.1) ∘ Function.invFun (M.phi p.2) := by
        funext x
        apply (bm.comp bn).1
        rw [Function.rightInverse_invFun (bm.comp bn).2]
        simp only [Function.comp_apply]
        rw [Function.rightInverse_invFun bn.2 _,Function.rightInverse_invFun bm.2 _]
      rw [he]
      exact ine.comp im
    · have hm : ContDiff ℝ ∞ (M.phi p.2) := M.smooth.comp (contDiff_const.prodMk contDiff_id)
      have hn : ContDiff ℝ ∞ (N.phi p.1) := N.smooth.comp (contDiff_const.prodMk contDiff_id)
      rw [fderiv_comp _ (hm.differentiable (by simp) _) (hn.differentiable (by simp) _)]
      change 0 < LinearMap.det ((fderiv ℝ (M.phi p.2) (N.phi p.1 y)).toLinearMap.comp
        (fderiv ℝ (N.phi p.1) y).toLinearMap)
      rw [LinearMap.det_comp]
      exact mul_pos (jm _) (jn _)

theorem along_tangent (M : D.Motion P) (v : P) (u : D.ScalarH1) {X : Point d → Point d}
    (he : ∀ x ∈ D.carrier, M.velocity v x = X x) :
    D.HasXderiv X u (M.along v u) := by
  refine EventuallyEq.trans (M.along_ae v u) ?_
  filter_upwards [ae_restrict_mem D.isOpen.measurableSet] with x hx
  simp only [he x hx]

end Motion

def SmoothOrbit (u : D.ScalarH1) : Prop :=
  ∀ {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] (M : D.Motion P),
    ∃ w : P → D.ScalarH1, ContDiffAt ℝ ∞ w 0 ∧
      ∀ᶠ p in 𝓝 0, ⇑(w p).val.fst =ᵐ[D.bulk] ⇑u.val.fst ∘ M.phi p

variable [NeZero d]

theorem SmoothOrbit.along {u : D.ScalarH1} (hu : D.SmoothOrbit u)
    (M : D.Motion P) (v : P) :
    ∃ z : D.ScalarH1, z.val.fst = M.along v u ∧ D.SmoothOrbit z := by
  obtain ⟨w,hw,he⟩ := hu M
  let z := fderiv ℝ w 0 v
  have hz : z.val.fst = M.along v u := by
    have h := D.scalarEmbed.hasFDerivAt.comp 0 (hw.differentiableAt (by simp)).hasFDerivAt
    have h' := M.pull_deriv (w := D.scalarEmbed ∘ w) (u := u) he h.differentiableAt v
    rw [h.fderiv] at h'
    exact h'
  refine ⟨z,hz,?_⟩
  intro Q _ _ N
  obtain ⟨W,hW,hE⟩ := hu (M.after N)
  let Z (q : Q) := fderiv ℝ (fun p => W (q,p)) 0 v
  have hs : ContDiffAt ℝ ∞ Z 0 :=
    (hW.fderiv (f := fun q p => W (q,p)) (g := fun _ => 0) contDiffAt_const
      (by simp : ∞ + 1 ≤ ∞)).clm_apply contDiffAt_const
  refine ⟨Z,hs,?_⟩
  have hd : ∀ᶠ q in 𝓝 (0 : Q), DifferentiableAt ℝ (fun p => W (q,p)) 0 := by
    have h1 := (hW.of_le (show 1 ≤ ∞ by simp)).eventually (by simp)
    filter_upwards [((continuous_id.prodMk continuous_const).tendsto (0 : Q)).eventually h1]
      with q hq
    exact (hq.differentiableAt (by simp)).comp 0
      ((differentiableAt_const _).prodMk differentiableAt_id)
  have he' : ∀ᶠ q in 𝓝 (0 : Q), ∀ᶠ p in 𝓝 (0 : P),
      ⇑(W (q,p)).val.fst =ᵐ[D.bulk] ⇑u.val.fst ∘ M.phi p ∘ N.phi q := by
    rw [show (0 : Q × P) = (0,0) from rfl, nhds_prod_eq] at hE
    exact hE.curry
  filter_upwards [hd,he',N.eventually_reparam] with q hq hq' hn
  obtain ⟨A,ha,_⟩ := hn
  have heq : D.scalarEmbed ∘ (fun p => W (q,p)) =ᶠ[𝓝 0] A.pull ∘ D.scalarEmbed ∘ w := by
    filter_upwards [he,hq'] with p hp hp'
    apply Lp.ext
    exact hp'.trans (EventuallyEq.trans (by rw [ha];exact EventuallyEq.rfl)
      ((A.pull_ae _).trans (A.quasi.ae_eq_comp hp)).symm)
  have hl := D.scalarEmbed.hasFDerivAt.comp 0 hq.hasFDerivAt
  have hr := A.pull.hasFDerivAt.comp 0 (D.scalarEmbed.hasFDerivAt.comp 0
    (hw.differentiableAt (by simp)).hasFDerivAt)
  have eq : (Z q).val.fst = A.pull z.val.fst := congrArg (fun L : P →L[ℝ] D.Bulk ℝ => L v)
    (hl.unique (hr.congr_of_eventuallyEq heq))
  rw [eq,← ha]
  exact A.pull_ae _

theorem SmoothOrbit.tGrad {u : D.ScalarH1} (hu : D.SmoothOrbit u) (n : ℕ) : D.TGrad n u := by
  induction n generalizing u with
  | zero => trivial
  | succ n ih =>
    intro X hs ht
    obtain ⟨M,v,hv⟩ := D.exists_motion hs ht
    obtain ⟨z,hz,ho⟩ := hu.along M.motion v
    exact ⟨z,hz.symm ▸ M.motion.along_tangent v u hv,ih ho⟩

end
end NavierStokes.Domain
