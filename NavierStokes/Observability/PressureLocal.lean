module

public import NavierStokes.Observability.PressureShift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-!
# Static pressure inequality with only a local gradient observation

The additive pressure normalization is chosen independently at each
time. The frozen estimate is invariant under this operation outside
the observation term.
-/

@[expose] public section

open Set MeasureTheory Filter InnerProductSpace
open scoped ContDiff Topology RealInnerProductSpace

noncomputable section

namespace NavierStokes.Observability.Heat

variable {d : ℕ} {D : Domain d}

variable {O : Domain d} {F : D.SpatialWeight O.carrier} {p η : Point d → ℝ}
    {L r M : ℝ}

theorem dir_shift (hp : ContDiff ℝ ∞ p) (c : ℝ) (i : Fin d) :
    dir i (fun x => p x - c) = dir i p := by
  funext x
  rw [dir,dir,← inner_gradient_left,← inner_gradient_left,gradient_shift hp]

theorem wallError_shift (D : Domain d) (η : Point d → ℝ)
    (hp : ContDiff ℝ ∞ p) (c : ℝ) :
    wallError D η (fun x => p x - c) = wallError D η p := by
  simp only [wallError,wallRemainder,dir_shift hp]

theorem pressGrad_shift (η : Point d → ℝ) (L r : ℝ)
    (hp : ContDiff ℝ ∞ p) (c : ℝ) :
    pressGrad η L r (fun x => p x - c) = pressGrad η L r p := by
  funext x
  rw [pressGrad,pressGrad,gradient_shift hp]

theorem pressSource_shift (η : Point d → ℝ) (L r : ℝ)
    (hp : ContDiff ℝ ∞ p) (c : ℝ) :
    pressSource η L r (fun x => p x - c) = pressSource η L r p := by
  funext x
  rw [pressSource,pressSource,lap,lap,gradient_shift hp]

theorem subdomain_measure (ho : O.carrier ⊆ D.carrier) :
    D.bulk.restrict O.carrier = O.bulk := by
  rw [Domain.bulk,Measure.restrict_restrict O.isOpen.measurableSet,inter_eq_left.mpr ho]

namespace SpatialBounds

variable {B : SpatialBounds F}

/-- Only values of ∇p are needed in the local term. All constants can
be fixed before choosing the time parameter r. -/
theorem WallJet.local_gradient [NeZero d] (H : B.WallJet L M) (ho : O.carrier ⊆ D.carrier)
    (hL : B.threshold ≤ L) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (r : ℝ), 2^4+2^8 ≤ r → 2*M^3 ≤ r →
      ∀ p : Point d → ℝ, ContDiff ℝ ∞ p →
      (∫ x, pressGrad F.f L r p x ∂D.bulk) ≤ B.comparison * (
        (∫ x, pressSource F.f L r p x ∂D.bulk) / r +
        C * r^2 * Real.exp (-2*A L r 1) * (∫ x, ‖gradient p x‖^2 ∂O.bulk) +
        M^5 * Real.exp (-2*A L r 0) / r^2 * wallError D F.f p) := by
  obtain ⟨C,hC,h⟩ := pressure_shift O
  have hn : 0 ≤ B.pressLocal L := by unfold pressLocal; positivity
  refine ⟨B.pressLocal L * C,by positivity,?_⟩
  intro r hr hr' p hp
  obtain ⟨c,hc⟩ := h p hp
  have he := H.elliptic O.isOpen.measurableSet hL hr hr'
    (show ContDiff ℝ ∞ (fun x => p x - c) from hp.sub contDiff_const)
  rw [pressGrad_shift _ _ _ hp,pressSource_shift _ _ _ hp,wallError_shift _ _ hp,
    subdomain_measure ho] at he
  refine he.trans (mul_le_mul_of_nonneg_left (add_le_add_left (add_le_add_right ?_ _) _)
    B.comparison_pos.le)
  refine (mul_le_mul_of_nonneg_left hc (show 0 ≤ B.pressLocal L * r^2 * Real.exp (-2*A L r 1)
    by positivity)).trans_eq ?_
  ring

end SpatialBounds

end NavierStokes.Observability.Heat
