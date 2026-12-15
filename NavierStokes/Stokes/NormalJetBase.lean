module

public import NavierStokes.Stokes.FiniteJet
public import NavierStokes.Stokes.NormalOrbit

/-! # Pressure jets under composition of wall-preserving maps -/

@[expose] public section

open Set MeasureTheory Filter
open scoped ContDiff Topology RealInnerProductSpace Distributions

noncomputable section

namespace NavierStokes.Domain

open High

variable {d : ℕ} (D : Domain d)

/-- Convergence at the identity of the first n derivatives of the pressure pullbacks. -/
def PressureJetOrbit (n : ℕ) (p : ℕ → D.Bulk ℝ) : Prop :=
  ∀ {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] (M : D.Motion P),
    ∃ w : ℕ → P → D.Bulk ℝ, JetConverges n w ∧
      ∀ m, ∀ᶠ s in 𝓝 0, ⇑(w m s) =ᵐ[D.bulk] ⇑(p m) ∘ M.phi s

variable {D} {P Q : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q]

theorem Motion.pressure_after (M : D.Motion P) (N : D.Motion Q) (v : P)
    {p : D.Bulk ℝ} {w : P → D.Bulk ℝ} {W : Q × P → D.Bulk ℝ}
    (hw : ContDiffAt ℝ ∞ w 0)
    (he : ∀ᶠ s in 𝓝 0, ⇑(w s) =ᵐ[D.bulk] ⇑p ∘ M.phi s)
    (hW : ContDiffAt ℝ ∞ W 0)
    (hE : ∀ᶠ s in 𝓝 0, ⇑(W s) =ᵐ[D.bulk] ⇑p ∘ (M.after N).phi s) :
    ∀ᶠ q in 𝓝 0, ⇑(fderiv ℝ W (q,0) (0,v)) =ᵐ[D.bulk]
      ⇑(fderiv ℝ w 0 v) ∘ N.phi q := by
  have heq : ∀ᶠ q in 𝓝 (0 : Q), ∀ᶠ s in 𝓝 (0 : P),
      ⇑(W (q,s)) =ᵐ[D.bulk] ⇑p ∘ M.phi s ∘ N.phi q := by
    rw [show (0 : Q × P) = (0,0) from rfl,nhds_prod_eq] at hE
    exact hE.curry
  have hd : ∀ᶠ q in 𝓝 (0 : Q), DifferentiableAt ℝ W (q,0) := by
    have h1 := (hW.of_le (show 1 ≤ ∞ by simp)).eventually (by simp)
    filter_upwards [((continuous_id.prodMk continuous_const).tendsto (0 : Q)).eventually h1]
      with q hq
    exact hq.differentiableAt (by simp)
  filter_upwards [heq,hd,N.eventually_reparam] with q hq hq' hn
  obtain ⟨A,ha,_⟩ := hn
  have eq : (W ∘ (fun s => (q,s))) =ᶠ[𝓝 0] A.pull ∘ w := by
    filter_upwards [he,hq] with s hew heW
    apply Lp.ext
    exact heW.trans (EventuallyEq.trans (by rw [ha];exact EventuallyEq.rfl)
      ((A.pull_ae _).trans (A.quasi.ae_eq_comp hew)).symm)
  have hl := hq'.hasFDerivAt.comp (0 : P)
    ((hasFDerivAt_const (𝕜 := ℝ) q (0 : P)).prodMk (hasFDerivAt_id (𝕜 := ℝ) (0 : P)))
  have hr := A.pull.hasFDerivAt.comp 0 (hw.differentiableAt (by simp)).hasFDerivAt
  have hz : fderiv ℝ W (q,0) (0,v) = A.pull (fderiv ℝ w 0 v) :=
    congrArg (fun L : P →L[ℝ] D.Bulk ℝ => L v)
      (hl.unique (hr.congr_of_eventuallyEq eq))
  rw [hz,← ha]
  exact A.pull_ae _

theorem Motion.pressure_limit [NeZero d] (M : D.Motion P) (v : P) (a : High.Field d)
    (he : ∀ x ∈ D.carrier, M.velocity v x = High.vector a x)
    {p : ℕ → D.Bulk ℝ} {q z : D.Bulk ℝ} {w : ℕ → P → D.Bulk ℝ}
    (hw : ∀ m, ContDiffAt ℝ ∞ (w m) 0)
    (hE : ∀ m, ∀ᶠ s in 𝓝 0, ⇑(w m s) =ᵐ[D.bulk] ⇑(p m) ∘ M.phi s)
    (ht : Tendsto p atTop (𝓝 q))
    (hz : Tendsto (fun m => fderiv ℝ (w m) 0 v) atTop (𝓝 z)) :
    act a (ofL2 D q) = ofL2 D z := by
  apply M.pressure_along v a he
  intro φ
  exact tendsto_nhds_unique
    ((((tendsto_const_nhds (x := fderiv ℝ (M.density φ.contDiff) 0 v)).inner (𝕜 := ℝ) ht).congr fun m => M.density_deriv φ.contDiff
      (D.testScalar_ae φ) (hE m) ((hw m).differentiableAt (by simp)) v))
    ((tendsto_const_nhds (x := D.testScalar φ)).inner (𝕜 := ℝ) hz).neg

end NavierStokes.Domain
