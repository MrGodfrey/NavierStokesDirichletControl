module

public import NavierStokes.Stokes.FiniteOperations

/-! # Passing finite tangential regularity from smooth scalar orbits to the limit -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ContDiff Topology

namespace NavierStokes.Domain

variable {d : ℕ} (D : Domain d)

def VelocityJetOrbit (n : ℕ) (u : ℕ → D.ScalarH1) : Prop :=
  ∀ {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] (M : D.Motion P),
    ∃ w : ℕ → P → D.ScalarH1, JetConverges n w ∧
      ∀ m, ∀ᶠ p in 𝓝 0, ⇑(w m p).val.fst =ᵐ[D.bulk] ⇑(u m).val.fst ∘ M.phi p

variable {D} [NeZero d] {n : ℕ} {u : ℕ → D.ScalarH1} {z : D.ScalarH1}
  {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

theorem VelocityJetOrbit.along (hu : D.VelocityJetOrbit (n+1) u)
    (ht : Tendsto u atTop (𝓝 z)) (M : D.Motion P) (v : P) :
    ∃ (b : ℕ → D.ScalarH1) (y : D.ScalarH1), y.val.fst = M.along v z ∧
      Tendsto b atTop (𝓝 y) ∧ D.VelocityJetOrbit n b := by
  obtain ⟨w,hw,he⟩ := hu M
  let b := fun m => fderiv ℝ (w m) 0 v
  obtain ⟨y,hy⟩ := (hw.step v).base
  have hb (m : ℕ) : (b m).val.fst = M.along v (u m) := by
    have h := D.scalarEmbed.hasFDerivAt.comp 0
      ((hw.smooth m).differentiableAt (by simp)).hasFDerivAt
    have h' := M.pull_deriv (w := D.scalarEmbed ∘ w m) (u := u m) (he m) h.differentiableAt v
    rw [h.fderiv] at h'
    exact h'
  refine ⟨b,y,?_,hy,?_⟩
  · exact tendsto_nhds_unique ((D.scalarEmbed.continuous.tendsto _).comp hy)
      ((((M.along v).continuous.tendsto _).comp ht).congr' (Eventually.of_forall fun m => (hb m).symm))
  intro Q _ _ N
  obtain ⟨W,hW,hE⟩ := hu (M.after N)
  refine ⟨_,(hW.step ((0,v) : Q × P)).precomp (ContinuousLinearMap.inl ℝ Q P),?_⟩
  intro m
  have hd : ∀ᶠ q in 𝓝 (0 : Q), DifferentiableAt ℝ (W m) (q,0) :=
    ((continuous_id.prodMk continuous_const).tendsto (0 : Q)).eventually
      ((((hW.smooth m).of_le (show 1 ≤ ∞ by simp)).eventually (by simp)).mono
        fun _ h => h.differentiableAt (by simp))
  have he' : ∀ᶠ q in 𝓝 (0 : Q), ∀ᶠ p in 𝓝 (0 : P),
      ⇑(W m (q,p)).val.fst =ᵐ[D.bulk] ⇑(u m).val.fst ∘ M.phi p ∘ N.phi q := by
    have h := hE m
    rw [show (0 : Q × P) = (0,0) from rfl,nhds_prod_eq] at h
    exact h.curry
  filter_upwards [hd,he',N.eventually_reparam] with q hq hq' hn
  obtain ⟨A,ha,_⟩ := hn
  have heq : D.scalarEmbed ∘ (fun p => W m (q,p)) =ᶠ[𝓝 0] A.pull ∘ D.scalarEmbed ∘ w m := by
    filter_upwards [he m,hq'] with p hp hp'
    apply Lp.ext
    exact hp'.trans (EventuallyEq.trans (by rw [ha]; exact EventuallyEq.rfl)
      ((A.pull_ae _).trans (A.quasi.ae_eq_comp hp)).symm)
  have hl := D.scalarEmbed.hasFDerivAt.comp 0
    (hq.hasFDerivAt.comp (0 : P) ((hasFDerivAt_const (𝕜 := ℝ) q (0 : P)).prodMk (hasFDerivAt_id (𝕜 := ℝ) (0 : P))))
  have hr := A.pull.hasFDerivAt.comp 0 (D.scalarEmbed.hasFDerivAt.comp 0
    ((hw.smooth m).differentiableAt (by simp)).hasFDerivAt)
  have eq : (fderiv ℝ (W m) (q,0) (0,v)).val.fst = A.pull (b m).val.fst :=
    congrArg (fun L : P →L[ℝ] D.Bulk ℝ => L v) (hl.unique (hr.congr_of_eventuallyEq heq))
  change ⇑(fderiv ℝ (W m) (q,0) (0,v)).val.fst =ᵐ[D.bulk] _
  rw [eq,← ha]
  exact A.pull_ae _

theorem VelocityJetOrbit.tGrad (hu : D.VelocityJetOrbit n u) (ht : Tendsto u atTop (𝓝 z)) :
    D.TGrad n z := by
  induction n generalizing u z with
  | zero => trivial
  | succ n ih =>
    intro X hs hx
    obtain ⟨M,v,hv⟩ := D.exists_motion hs hx
    obtain ⟨b,y,hy,hb,ho⟩ := VelocityJetOrbit.along hu ht M.motion v
    exact ⟨y,hy.symm ▸ M.motion.along_tangent v z hv,ih ho hb⟩

end NavierStokes.Domain
