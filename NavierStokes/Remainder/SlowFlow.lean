module

public import NavierStokes.Remainder.SlowExact
public import NavierStokes.Remainder.SlowSolution
public import NavierStokes.Spaces.VDensity
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # The slow trajectory for an arbitrary target in the form domain (§3.3) -/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
noncomputable section

namespace NavierStokes.Domain

open Strong Remainder

variable {d : ℕ} [NeZero d] {D : Domain d} {ω₀ : Set (Point d)} {ε₀ η : ℝ}
    {N : D.VGraph →L[ℝ] D.Velocity →L[ℝ] D.Velocity} {x u : D.VGraph}

theorem slowFlow_smooth_target (hd : d = 2 ∨ d = 3)
    (hn : Relative (V := D.VGraph) (H := D.Velocity) D.massInclusion N)
    (ha : Advects D N) (hp : D.Prepared N x) (hω : D.IsInteriorControl ω₀)
    (hu : u.val ∈ D.smoothSolenoidalJets) (he₀ : 0 < ε₀) (hη : 0 < η) :
    ∃ B : Set (Point d), D.IsInteriorControl B ∧ closure B ⊆ ω₀ ∧
    ∃ ε ∈ Ioo 0 ε₀, ∀ κ : ℝ, 0 < κ → ∃ S : D.SlowFlow B ω₀ ε κ,
      S.U 0 =ᵐ[D.bulk] D.VEmbed x ∧
      ∃ z : D.VGraph, ‖z‖ < η ∧ S.U ε =ᵐ[D.bulk] D.VEmbed (x-u+z) := by
  obtain ⟨w₀,hx,hz⟩ := hp.smooth hd hn ha
  obtain ⟨w,hw,hc,hs,_⟩ := (D.mem_smoothSolenoidalJets_iff _).mp hu
  obtain ⟨B,hB,hsub,L,hL,h⟩ := approxSlow hd hω (represents_solenoidal (v := x) hx) hz
    (represents_solenoidal (v := u) hw) hc hs
  obtain ⟨C,hC,hsol⟩ := ApproxSlow.solution_for hn hL
  obtain ⟨ε,he,hl⟩ := exists_between (show (0:ℝ) < min (min ε₀ 1) (min (1/C) (η^2/C))
    by positivity)
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hl
  obtain ⟨hs₁,hs₂⟩ := lt_min_iff.mp h₂
  have hsmall : C*ε < 1 := by rw [mul_comm]; exact (lt_div_iff₀ hC).mp hs₁
  have hsmall' : C*ε < η^2 := by rw [mul_comm]; exact (lt_div_iff₀ hC).mp hs₂
  obtain ⟨he',he''⟩ := lt_min_iff.mp h₁
  refine ⟨B,hB,hsub,ε,⟨he,he'⟩,fun κ hκ => ?_⟩
  obtain ⟨S⟩ := h ε κ he he''.le hκ
  obtain ⟨P⟩ := S.data
  obtain ⟨v,r,g,hv,hbound⟩ := hsol P he he''.le hsmall
  obtain ⟨Y,hy,hf⟩ := P.exact_flow hd hn ha hx hp he hv (u := u) hw
  refine ⟨Y,hy,v ε,?_,hf⟩
  nlinarith [(hbound ε (right_mem_Icc.mpr he.le)).1,norm_nonneg (v ε)]

/-- The size of the slip amplitudes can be prescribed after the duration is chosen. -/
theorem slowFlow (hd : d = 2 ∨ d = 3)
    (hn : Relative (V := D.VGraph) (H := D.Velocity) D.massInclusion N)
    (ha : Advects D N) (hp : D.Prepared N x) (hω : D.IsInteriorControl ω₀)
    (y : D.VGraph) (he₀ : 0 < ε₀) (hη : 0 < η) :
    ∃ B : Set (Point d), D.IsInteriorControl B ∧ closure B ⊆ ω₀ ∧
    ∃ ε ∈ Ioo 0 ε₀, ∀ κ : ℝ, 0 < κ → ∃ S : D.SlowFlow B ω₀ ε κ,
      S.U 0 =ᵐ[D.bulk] D.VEmbed x ∧
      ∃ z : D.VGraph, ‖z‖ < η ∧ S.U ε =ᵐ[D.bulk] D.VEmbed (y+z) := by
  obtain ⟨w,hw,hw'⟩ := D.VGraph_smooth_approx (x-y)
  obtain ⟨n,hn'⟩ := (Metric.tendsto_nhds.mp hw' (η/2) (half_pos hη)).exists
  rw [dist_comm,dist_eq_norm] at hn'
  obtain ⟨B,hB,hsub,ε,he,h⟩ := slowFlow_smooth_target hd hn ha hp hω
    (u := w n) (hw n) he₀ (half_pos hη)
  refine ⟨B,hB,hsub,ε,he,fun κ hκ => ?_⟩
  obtain ⟨S,hx,z,hz,hf⟩ := h κ hκ
  refine ⟨S,hx,x-y-w n+z,(norm_add_le _ _).trans_lt ?_,?_⟩
  · linarith
  · rw [show y+(x-y-w n+z) = x-w n+z by abel]
    exact hf

end NavierStokes.Domain
