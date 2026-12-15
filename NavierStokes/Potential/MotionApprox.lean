module

public import NavierStokes.Potential.MotionUniform
import Mathlib.Tactic.Positivity

/-! # The trace-corrected reference and its uniform bounds (§3.3, Step 1) -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace NavierStokes.Domain

variable {d : ℕ} {D : Domain d} {B C K ω₀ : Set (Point d)} {M : D.ReturnMotion B C K}
  {w₀ w : Point d → Point d} {ε κ L : ℝ}

/-- Approximate slow trajectory with a bounded residual. -/
structure ApproxSlow (D : Domain d) (B ω₀ : Set (Point d)) (ε κ L : ℝ)
    (w₀ w : Point d → Point d) where
  A : D.SlipFamily B (Ioo 0 ε) κ
  U : ℝ → Point d → Point d
  p : ℝ → Point d → ℝ
  f : SpaceTime d → Point d
  smooth : ContDiffOn ℝ ∞ (Function.uncurry U) (univ ×ˢ closure D.carrier)
  pressure : D.ScalarFamily p
  force : ContDiff ℝ ∞ f
  compact : HasCompactSupport f
  support : tsupport f ⊆ Ioo 0 ε ×ˢ ω₀
  solenoidal : ∀ t, D.SmoothSolenoidal (U t)
  wall : ∀ t, ∀ x ∈ frontier D.carrier, ∀ i, U t x i = A.mean i t x
  tangent : ∀ t, ∀ x ∈ frontier D.carrier, ⟪D.normal x,U t x⟫ = 0
  initial : ∀ᶠ t in 𝓝 0, EqOn (U t) w₀ (closure D.carrier)
  final : ∀ᶠ t in 𝓝 ε, EqOn (U t) (w₀-w) (closure D.carrier)
  bound : ∀ t ∈ Icc 0 ε, D.spatialBound 2 (U t) (L/ε)
  residual : ∀ t ∈ Icc 0 ε, MemLp (fun x => D.closedNS U p t x - f (t,x)) 2 D.bulk ∧
    lpNorm (fun x => D.closedNS U p t x - f (t,x)) 2 D.bulk ≤ L

namespace ReturnMotion.Material

variable [NeZero d] (P : M.Material w₀ w) {φ : ℝ → Point d → ℝ}
  (T : D.TubeWidth) (A : D.SlipFamily B (Ioo 0 ε) κ)

theorem corrected_near {a : ℝ} {F : Point d → Point d} (hε : 0 < ε)
    (hc : tsupport (P.correction T A) ⊆ Ioo 0 ε) (ha : a ∉ Ioo (0:ℝ) 1)
    (h : ∀ᶠ t in 𝓝 a, EqOn (P.v t) F (closure D.carrier)) :
    ∀ᶠ t in 𝓝 (a*ε), EqOn (P.corrected T A t) F (closure D.carrier) := by
  have hu : a ∉ tsupport M.U := fun h => ha (M.support h)
  have hz : a*ε ∉ tsupport (P.correction T A) := by
    intro h
    obtain ⟨h₁,h₂⟩ := hc h
    exact ha ⟨(pos_of_mul_pos_left h₁ hε.le),lt_of_mul_lt_mul_right
      (h₂.trans_eq (one_mul ε).symm) hε.le⟩
  have ht : Tendsto (fun t : ℝ => t/ε) (𝓝 (a*ε)) (𝓝 a) := by
    simpa only [id_eq,mul_div_cancel_right₀ _ hε.ne'] using
      (continuous_id.div_const ε).tendsto (a*ε)
  filter_upwards [ht.eventually h,ht.eventually (notMem_tsupport_iff_eventuallyEq.mp hu),
    notMem_tsupport_iff_eventuallyEq.mp hz] with t hv hU hC
  have hU' : M.U (t/ε) = 0 := hU
  have hC' : P.correction T A t = 0 := hC
  rw [corrected,reference,hU',smul_zero,zero_add,hC',add_zero]
  exact hv

include P in
theorem approximate (hd : d < 5) (hb : D.IsInteriorControl B)
    (hb' : closure B ⊆ ω₀) (hc' : closure C ⊆ ω₀) (hω : ω₀ ⊆ D.carrier)
    (hK : K ⊆ D.carrier) (hz : EqOn w₀ 0 (frontier D.carrier))
    (h₀ : D.SmoothSolenoidal w₀) (h : D.SmoothSolenoidal w) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ ε κ : ℝ, 0 < ε → ε ≤ 1 → 0 < κ →
      Nonempty (D.ApproxSlow B ω₀ ε κ L w₀ w) := by
  obtain ⟨φ,hφ,_,hp⟩ := M.timePotential
  obtain ⟨T⟩ := D.tubeWidth_exists
  have hB := hb'.trans hω
  have hC := hc'.trans hω
  obtain ⟨L,hL,hU⟩ := P.uniform T hφ hB hC
  refine ⟨L,hL,?_⟩
  intro ε κ hε hε' hκ
  obtain ⟨A,hA⟩ := P.synthesize hd hφ hp hb hK hz h₀ h hε 3 3 (sq_pos_of_pos hε) hκ
  have hi := hU ε κ hε hε' A hA
  have hs := P.correction_support T A hφ hp hb hK hz h₀ h hε
  refine ⟨⟨A,P.corrected T A,P.pressure φ ε,P.force φ ε,P.corrected_smooth T A,
    P.pressure_smooth hφ ε,P.force_smooth hφ ε hB hC,P.force_compact hφ hp hε hB hC,
    P.force_inside hφ hp hε hb' hc',P.corrected_solenoidal T A hK hz,?_,?_,?_,?_,
    fun t ht => (hi t ht).1,fun t ht => (hi t ht).2⟩⟩
  · intro t x hx i
    rw [P.corrected_wall T A t hx,A.signal_apply]
  · intro t x hx
    rw [P.corrected_wall T A t hx,A.signal_tangent t hx]
  · simpa only [zero_mul] using P.corrected_near T A hε hs
      (a := 0) (fun h => h.1.false) (P.v_initial h₀ le_rfl)
  · simpa only [one_mul] using P.corrected_near T A hε hs
      (a := 1) (fun h => h.2.false) (P.v_final h₀ h le_rfl)

end ReturnMotion.Material

theorem approxSlow [NeZero d] (hd : d = 2 ∨ d = 3) (hω : D.IsInteriorControl ω₀)
    (h₀ : D.SmoothSolenoidal w₀) (hz : EqOn w₀ 0 (frontier D.carrier))
    (h : D.SmoothSolenoidal w) (hw : HasCompactSupport w) (hs : tsupport w ⊆ D.carrier) :
    ∃ B : Set (Point d), D.IsInteriorControl B ∧ closure B ⊆ ω₀ ∧
      ∃ L : ℝ, 0 ≤ L ∧ ∀ ε κ : ℝ, 0 < ε → ε ≤ 1 → 0 < κ →
        Nonempty (D.ApproxSlow B ω₀ ε κ L w₀ w) := by
  obtain ⟨x,r,hr,hb⟩ := hω.exists_ball
  have hB : D.IsInteriorControl (ball x r) :=
    ⟨⟨x,mem_ball_self hr⟩,isOpen_ball,ball_subset_closedBall.trans (hb.trans hω.2.2)⟩
  have hc := closure_ball_subset_closedBall.trans hb
  obtain ⟨M⟩ := D.returnMotion (by omega) hB hB hw hs
  obtain ⟨P⟩ := M.material hw h₀.smooth
    (show ContDiff ℝ ∞ w from by
      apply contDiff_iff_contDiffAt.mpr
      intro y
      by_cases hy : y ∈ tsupport w
      · exact h.smooth.contDiffAt (mem_of_superset (D.isOpen.mem_nhds (hs hy)) subset_closure)
      exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp hy))
    Subset.rfl
  exact ⟨_,hB,hc,P.approximate (by omega) hB hc hc hω.2.2 hs hz h₀ h⟩

end NavierStokes.Domain
