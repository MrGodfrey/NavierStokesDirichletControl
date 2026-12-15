module

public import NavierStokes.Potential.Orbit
public import NavierStokes.Spaces.HighNeumann

/-! Smooth data yield Neumann solutions smooth up to the boundary. -/

@[expose] public section

namespace NavierStokes.Domain

open Set MeasureTheory Filter
open scoped ContDiff

variable {d : ℕ} [NeZero d] (D : Domain d) {f : D.Bulk ℝ} {g : Point d → ℝ}

theorem neumann_orbit (hg : ContDiff ℝ ∞ g) (he : ⇑f =ᵐ[D.bulk] g) :
    D.SmoothOrbit (D.neumann f) := by
  intro P _ _ M
  let c := (∫ x, f x ∂D.bulk) / volume.real D.carrier
  apply M.smooth_input (g := fun x => g x - c) (hg.sub contDiff_const)
  refine (D.centered_ae f).trans ?_
  filter_upwards [he] with x hx
  simp [hx,c]

theorem neumann_all (hg : ContDiff ℝ ∞ g) (he : ⇑f =ᵐ[D.bulk] g) :
    D.HasAllGrad (D.neumann f).val.fst :=
  neumann_hasAllGrad_of_tGrad (SmoothOrbit.tGrad (D.neumann_orbit hg he)) (hasAllGrad_of_smooth hg he)

theorem neumann_smoothOn (hg : ContDiff ℝ ∞ g) (he : ⇑f =ᵐ[D.bulk] g) :
    ContDiffOn ℝ ∞ (D.highRep (D.neumann f).val.fst) (closure D.carrier) ∧
      D.highRep (D.neumann f).val.fst =ᵐ[D.bulk] (D.neumann f).val.fst :=
  (D.neumann_all hg he).highRep_smoothOn

end NavierStokes.Domain
