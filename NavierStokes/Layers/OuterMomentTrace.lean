module

public import NavierStokes.Layers.OuterMoment
public import NavierStokes.Layers.InnerCell
import Mathlib.Tactic.Abel

/-! # Exact tangential trace of the driven leading cell -/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
noncomputable section

namespace NavierStokes.Domain.SlowFlow

open Layers TubeWidth

variable {d : ℕ} {D : Domain d} {B Q : Set (Point d)} {ε κ t : ℝ} {x : Point d}
  (S : D.SlowFlow B Q ε κ) (T : D.TubeWidth) (G : S.Ambient)
  (A : ∀ i, (S.A.mode i).Ambient) (F : FourierSum d (Fin S.A.count))

theorem driven_trace
    (hf : ∀ i, F.g i = wave (S.A.n i) (-1 / root (S.A.n i)))
    (hm : ∀ i, avg (F.g i) = 0)
    (hn : ∀ i t, t ∈ Icc 0 ε → ∀ x ∈ frontier D.carrier,
      ⟪D.normal x,F.F i t x⟫ = D.surfaceDiv (S.A.amplitudeLift T i t) x)
    {w : Sheet d ℝ} (hw : T.OuterSlope ε (modes (S.A.carrierModes A)) w)
    {I : Type} [Fintype I] {R : Roster d ε I}
    (hr : R.sheet = S.A.firstSource T (modes (S.A.carrierModes A)) (modes F + slowPart G.U) w)
    (hb : F.Active ε) (ht : t ∈ Icc 0 ε) (hx : x ∈ frontier D.carrier) (θ : ℝ) :
    (R.driven D F hb).trace t θ x =
      -wallProjection (D.normalExtension x) (F.eval t θ x) - G.U t x := by
  have he : R.meanDefect D t x = -G.U t x := by
    apply PiLp.ext
    intro i
    have ha := R.moment D t x i
    rw [hr] at ha
    exact ha.value.symm.trans (S.firstSource_moment T G A F hf hn hw ht hx i).value
  have hz : boundaryMean D F = 0 := by simp [boundaryMean,hm]
  rw [R.driven_trace D F hb, Roster.defect,hz,add_zero,he]
  abel

end NavierStokes.Domain.SlowFlow
