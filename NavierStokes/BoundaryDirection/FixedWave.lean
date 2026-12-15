module

public import NavierStokes.BoundaryDirection.FixedEquation
public import NavierStokes.BoundaryDirection.WaveFixed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Approximation along a fixed slow trajectory -/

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

theorem SlowSolution.approximate (hP : SlowSolution (Y := Y) H P y)
    (hY : S.Localized W Y.U.uncurry) (X : Blocks T n M 1 P.U.uncurry H.driver)
    (hδ : 0 < δ) (A : WaveEstimate D W.span 0 C δ P.U.uncurry (X.field bandTone δ))
    {M' : ℝ} (h : ∀ t ∈ Icc a b, ∀ x ∈ D.carrier, ‖P.U t x‖ ≤ M' ∧
      D.wallDist x * ‖fderiv ℝ (P.U t) x‖ ≤ M')
    (hr : Rapid D (sectionAt (P.U.uncurry + X.field bandTone δ)) A.load_smooth.continuous
      a b (√δ) M' κ) :
    Nonempty (Approximation D Γ a b (W.l+W.right) (√δ) M' κ Y y) := by
  refine ⟨⟨sectionAt (P.U.uncurry + X.field bandTone δ),sectionAt (P.p.uncurry + A.P),A.load,H.normal δ,A.load_smooth.continuous,
    P.smooth.add A.smooth,fun t _ => section_smooth (P.pressure.add A.pressure) t,
    fun t ht x hx => (A.flow_exact (hP.exactAt t ht) hx).1,
    fun t ht x hx => (A.flow_exact (hP.exactAt t ht) hx).2,hr,
    fun t ht x hx => A.flow_tail h ht hx,H.normal_smooth Y.smooth δ,
    H.normal_compact δ,H.normal_wall δ,?_,?_,?_⟩⟩
  · intro t ht x hx
    exact H.trace hY ht hx (hP.wall t ht x hx) (X.wall bandTone hδ t hx)
  · filter_upwards [hP.start,ae_restrict_mem D.isOpen.measurableSet] with x hx hd
    exact hx.trans (A.flow_quiet (fun he => lt_irrefl a (W.outer he).1) hd).symm
  filter_upwards [hP.finish,ae_restrict_mem D.isOpen.measurableSet] with x hx hd
  rw [A.flow_quiet (t := b) (fun he => lt_irrefl b (W.outer he).2) hd]
  exact hx

theorem SlowSolution.fixed (hP : SlowSolution (Y := Y) H P y)
    (hY : S.Localized W Y.U.uncurry) (X : Blocks T n M 1 P.U.uncurry H.driver)
    (hn : 4 ≤ n) (hw : WaveBounds D T (bandTone (D := D) (z := z)) 0 M)
    (hκ : 0 < κ) :
    ∃ s ∈ Ico a b, ∃ M' : ℝ, 0 ≤ M' ∧ ∀ ρ : ℝ, 0 < ρ → ∃ δ ∈ Ioc (0:ℝ) ρ,
      Nonempty (Approximation D Γ a b s δ M' κ Y y) := by
  obtain ⟨C,hC,hc⟩ := hw
  have hC' := zero_le_one.trans hC
  obtain ⟨M',r,hM',hr,h,ha⟩ :=
    Blocks.rapid T (bandTone (D := D) (z := z)) a b P.smooth (zero_le_one.trans X.positive)
      (add_nonneg hC' (sq_nonneg C)) hκ
  refine ⟨W.l+W.right,⟨by linarith [W.start,W.ordered,W.positive,W.pos],W.stop⟩,M',hM',?_⟩
  intro ρ hρ
  let δ := min (min r 1) (ρ^2)
  have hδ : 0 < δ := by unfold δ; positivity
  have hd : δ ≤ min r 1 := min_le_left ..
  have hδ' : δ ∈ Ioc (0:ℝ) 1 := ⟨hδ,hd.trans (min_le_right ..)⟩
  obtain ⟨A⟩ := hc X hn le_rfl δ hδ'
  rw [mul_one] at A
  have he := ha X (by omega) le_rfl δ ⟨hδ,hd.trans (min_le_left ..)⟩ A.load_smooth.continuous
    (fun t _ => A.load_norm hδ' hC' t) (fun t _ => A.load_weight hδ' hC' t)
  exact ⟨√δ,⟨Real.sqrt_pos.2 hδ,(Real.sqrt_le_iff.mpr ⟨hρ.le,min_le_right ..⟩)⟩,
    hP.approximate hY X hδ A h he⟩
end NavierStokes.BoundaryDirection
