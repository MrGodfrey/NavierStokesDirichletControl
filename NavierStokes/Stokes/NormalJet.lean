module

public import NavierStokes.Stokes.NormalJetBase
public import NavierStokes.Stokes.FiniteOperations

/-! # Finite tangential regularity of the limiting Stokes pressure -/

@[expose] public section

open Set MeasureTheory Filter
open scoped ContDiff Topology

noncomputable section

namespace NavierStokes.Domain

open High

variable {d : ℕ} [NeZero d] {D : Domain d} {P : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P] {n : ℕ}
  {p : ℕ → D.Bulk ℝ} {q : D.Bulk ℝ}

theorem PressureJetOrbit.along (h : D.PressureJetOrbit (n+1) p)
    (ht : Tendsto p atTop (𝓝 q)) (M : D.Motion P) (v : P) (a : High.Field d)
    (he : ∀ x ∈ D.carrier, M.velocity v x = High.vector a x) :
    ∃ (r : ℕ → D.Bulk ℝ) (z : D.Bulk ℝ), D.PressureJetOrbit n r ∧
      Tendsto r atTop (𝓝 z) ∧ act a (ofL2 D q) = ofL2 D z := by
  obtain ⟨w,hw,hE⟩ := h M
  obtain ⟨z,hz⟩ := (hw.step v).base
  refine ⟨fun m => fderiv ℝ (w m) 0 v,z,?_,hz,M.pressure_limit v a he hw.smooth hE ht hz⟩
  intro Q _ _ N
  obtain ⟨W,hW,hE'⟩ := h (M.after N)
  exact ⟨_,(hW.step ((0,v) : Q × P)).precomp (ContinuousLinearMap.inl ℝ Q P),
    fun m => M.pressure_after N v (hw.smooth m) (hE m) (hW.smooth m) (hE' m)⟩

theorem PressureJetOrbit.pGrad (h : D.PressureJetOrbit n p) (ht : Tendsto p atTop (𝓝 q)) :
    PGrad n (ofL2 D q) := by
  induction n generalizing p q with
  | zero => exact reg_ofL2 _
  | succ n ih =>
    refine ⟨reg_ofL2 _,fun a ha => ?_⟩
    obtain ⟨M,v,hv⟩ := D.exists_motion (vector_smooth a) ha.inner
    obtain ⟨r,z,hr,hz,he⟩ := h.along ht M.motion v a hv
    rw [he]
    exact ih hr hz

end NavierStokes.Domain
