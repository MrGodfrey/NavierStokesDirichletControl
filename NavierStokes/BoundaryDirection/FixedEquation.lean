module

public import NavierStokes.BoundaryDirection.FixedForce
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Residual equation and unforced terminal interval -/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ContDiff RealInnerProductSpace
noncomputable section

namespace NavierStokes.BoundaryDirection

open Domain Remainder Linear Linear.Boundary.Entry Strong NormalWave Real

variable {d : ℕ} {D : Domain d} {T : D.TubeWidth} {a b s t δ ε B M C κ : ℝ}
  {z : Point d} {Γ : Set (Point d)} [Fintype (Index D z)] {S : Patch T z Γ}
  {W : Window a b} {Y P : Pair d} {k n : ℕ} {H : Family S W Y.U.uncurry k B ε}
  {y : D.VGraph}

namespace WaveEstimate

variable {E : SpaceTime d → Point d}
  (A : WaveEstimate D W.span n C δ P.U.uncurry E)

include A in
theorem flow_quiet (ht : t ∉ W.span) {x : Point d} (hx : x ∈ D.carrier) :
    sectionAt (P.U.uncurry + E) t x = P.U t x := by
  change P.U t x + E (t,x) = _
  rw [A.off t ht x (subset_closure hx),add_zero]

theorem flow_tail (h : ∀ t ∈ Icc a b, ∀ x ∈ D.carrier, ‖P.U t x‖ ≤ M ∧
      D.wallDist x * ‖fderiv ℝ (P.U t) x‖ ≤ M)
    (ht : t ∈ Ioo (W.l + W.right) b) {x : Point d} (hx : x ∈ D.carrier) :
    A.load (t,x) = 0 ∧ ‖sectionAt (P.U.uncurry + E) t x‖ ≤ M ∧
      D.wallDist x * ‖fderiv ℝ (sectionAt (P.U.uncurry + E) t) x‖ ≤ M := by
  have hn : t ∉ W.span := fun hc => ht.1.not_ge hc.2
  have he : sectionAt (P.U.uncurry + E) t =ᶠ[𝓝 x] P.U t :=
    by
      filter_upwards [D.isOpen.mem_nhds hx] with u hu
      exact A.flow_quiet hn hu
  rw [he.self_of_nhds,he.fderiv_eq]
  exact ⟨A.load_zero _ hn x (subset_closure hx),h t
    ⟨by linarith [W.start,W.ordered,W.pos,W.positive,ht.1],ht.2.le⟩ x hx⟩

theorem flow_exact (hP : P.ExactAt D t) {x : Point d} (hx : x ∈ D.carrier) :
    Piola.div (sectionAt (P.U.uncurry + E) t) x = 0 ∧
    D.pointNS (sectionAt (P.U.uncurry + E)) (sectionAt (P.p.uncurry + A.P)) t x = A.load (t,x) := by
  constructor
  · change Piola.div (P.U t + sectionAt E t) x = 0
    rw [NormalOuter.div_add (P.slice t) (section_smooth A.smooth t),(hP x hx).1,A.div t x hx,zero_add]
  have he := A.residual _ P.pressure t x hx
  change D.pointNS _ _ _ _ - D.pointNS P.U P.p t x = A.load (t,x) at he
  rwa [(hP x hx).2,sub_zero] at he

end WaveEstimate

end NavierStokes.BoundaryDirection
