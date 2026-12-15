module

public import NavierStokes.BoundaryLocal.BodyDerivative
public import NavierStokes.BoundaryLocal.EllipticJet

/-! # Estimates for all mixed derivatives of a smooth ambient force -/

@[expose] public section

open Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section

namespace NavierStokes.Linear

open Domain Strong Pressure

variable {d : ℕ} (D : Domain d) {F : SpaceTime d → Point d}
    (hF : ContDiff ℝ ∞ F) {R : ℝ} {I : Set ℝ} {t : ℝ} {k j : ℕ}

theorem bodySobolev_bound (hR : 0 ≤ R)
    (hf : ∀ x ∈ D.carrier, JetBound (j+k) F (t,x) R) :
    JetBound j (bodySobolev D hF k) t (R * ‖D.scalarOne‖) := by
  induction j generalizing F with
  | zero =>
    apply JetBound.zero
    exact bodySlice_bound D hF k t hR fun l hl x hx =>
      (hf x hx).space hF l (by omega)
  | succ j ih =>
    apply JetBound.succ
    · exact bodySlice_bound D hF k t hR fun l hl x hx =>
        (hf x hx).space hF l (by omega)
    rw [bodySobolev_derivative]
    exact ih (timePartial_smooth hF) fun x hx =>
      ((hf x hx).lower (show j+k+1 ≤ j+1+k by omega)).timePartial hF

theorem body_force_bound (hR : 0 ≤ R)
    (hf : ∀ x ∈ D.carrier, JetBound (j+k) F (t,x) R) :
    SobolevJet D k j (bodySlice D hF.continuous) I t (R * ‖D.scalarOne‖) :=
  ⟨bodySobolev D hF k,(bodySobolev_smooth D hF k).contDiffOn,
    fun s _ => bodySobolev_apply D hF k s,bodySobolev_bound D hF hR hf⟩

theorem body_time_bound (hR : 0 ≤ R)
    (hf : ∀ x ∈ D.carrier, JetBound j F (t,x) R) :
    JetBound j (bodySlice D hF.continuous) t (‖D.vectorSobolevEmbed 0‖*(R * ‖D.scalarOne‖)) :=
  (body_force_bound D hF (k := 0) (j := j) hR hf).jet isOpen_univ (mem_univ t)

theorem body_force_smooth : ContDiff ℝ ∞ (bodySlice D hF.continuous) :=
  contDiffOn_univ.mp ((D.vectorSobolevEmbed 0).contDiff.comp_contDiffOn
    (bodySobolev_smooth D hF 0).contDiffOn |>.congr
      fun s _ => (bodySobolev_apply D hF 0 s).symm)

end NavierStokes.Linear
