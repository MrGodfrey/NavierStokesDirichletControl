module

public import NavierStokes.Remainder.PhysicalFast
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Closing the fast-remainder estimate on a physical bounded domain

The absorption threshold depends only on the domain, and is selected
before the amplitude of the outer profiles or their derivatives is bounded.
This order of quantifiers is needed in the separated-frequency construction. -/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ContDiff RealInnerProductSpace
noncomputable section

namespace NavierStokes.Remainder

open Domain Strong Linear

variable {d : ℕ} {D : Domain d} {G : Background d} {a b s t δ C H M : ℝ}
    {v : D.VGraph} {W : Point d → Point d} {hd : d = 2 ∨ d = 3}
    {N : D.VGraph →L[ℝ] D.Velocity →L[ℝ] D.Velocity}


open Pressure

private theorem terminal_radius {ε η : ℝ} (hε : 0 < ε) (hs : s < b)
    (hη : 0 < η) (C : ℝ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ ρ → δ < ε ∧ δ ≤ 1 ∧
      ∀ z : ℝ, (b-s)*z^2 ≤ C*δ^2 → z < η := by
  have h₁ : ∀ᶠ δ : ℝ in 𝓝 0, δ < ε := gt_mem_nhds hε
  have h₂ : ∀ᶠ δ : ℝ in 𝓝 0, δ < 1 := gt_mem_nhds zero_lt_one
  have h₃ : ∀ᶠ δ : ℝ in 𝓝 0, C*δ^2 < (b-s)*η^2 :=
    (continuousAt_const.mul (continuousAt_id.pow 2)).eventually_lt continuousAt_const (by
      have := sub_pos.mpr hs
      simpa using mul_pos this (sq_pos_of_pos hη))
  obtain ⟨r,hr,h⟩ := Metric.mem_nhds_iff.mp (h₁.and (h₂.and h₃))
  refine ⟨r/2,half_pos hr,fun δ hδ hle => ?_⟩
  have hm := h (show δ ∈ Metric.ball (0:ℝ) r by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos hδ]
    exact hle.trans_lt (half_lt_self hr))
  refine ⟨hm.1,hm.2.1.le,fun z hz => ?_⟩
  by_contra! he
  exact (hz.trans_lt hm.2.2).not_ge
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hη.le he 2) (sub_pos.mpr hs).le)

set_option maxHeartbeats 700000 in
theorem rapid_correction [NeZero d]
    (hn : Relative (V := D.VGraph) (H := D.Velocity) D.massInclusion N)
    (hc : Realizes D hd N) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ {a b s : ℝ}, a ≤ s → s < b →
    ∀ M : ℝ, 0 ≤ M → ∀ η : ℝ, 0 < η → ∃ ρ : ℝ, 0 < ρ ∧
    ∀ {δ : ℝ} {G : Background d} {L : NavierStokes.Force d} (hr : Continuous L),
      0 < δ → δ ≤ ρ → (∀ t ∈ Icc a b, D.SmoothSolenoidal (G.slice t)) →
      Rapid D G.slice hr a b δ M κ →
      (∀ t ∈ Ioo s b, ∀ z ∈ D.carrier, L (t,z) = 0 ∧ ‖G.slice t z‖ ≤ M ∧
        D.wallDist z * ‖fderiv ℝ (G.slice t) z‖ ≤ M) →
      ∃ w r g, Evolution (V := D.VGraph) (H := D.Velocity) D.massInclusion N (G.forward D)
        a b 0 (-bodySlice D hr) w r g ∧ ‖w b‖ < η := by
  obtain ⟨H,hH,hh⟩ := D.hardy_exists
  let κ := 1/8 / H^2
  have hκ : 0 < κ := by unfold κ; positivity
  have hk : κ*H^2 ≤ 1/8 := (div_mul_cancel₀ _ (by positivity : H^2 ≠ 0)).le
  refine ⟨κ,hκ,?_⟩
  intro a b s has hsb M hM η hη
  let C := max (max (1+M) (M*H)) (max (driftFactor H M) ((d : ℝ)*‖D.VEmbedFour hd‖^2))
  have hu : 1+M ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have hv : M*H ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  have hb : driftFactor H M ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hq : (d : ℝ)*‖D.VEmbedFour hd‖^2 ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  have hC : 0 ≤ C := (by positivity : 0 ≤ 1+M).trans hu
  obtain ⟨K,ε,_,hε,hsol⟩ := fast_existence (V := D.VGraph) (H := D.Velocity)
    (i := D.massInclusion) (N := N) D.massInclusion_compact D.massInclusion_injective
      hn hC (hc.conservative hq) (b-a)
  obtain ⟨ρ,hρ,hscale⟩ := terminal_radius hε hsb hη
    ((1+(b-s)*(2*(driftFactor H M+K)^2)) * (2*massFactor C (b-a)))
  refine ⟨ρ,hρ,?_⟩
  intro δ G L hr hδ hle hg h htail
  obtain ⟨he,h1,hz⟩ := hscale δ hδ hle
  obtain ⟨P,hP⟩ := h.fast (G := G) hg hH hh hκ.le hk hδ h1 hM hu hv hb
  have hR := (bodySlice_memLp D hr a b).mono_measure
    (Measure.restrict_mono Ioo_subset_Icc_self le_rfl)
  obtain ⟨w,r,g,hw,_,_,hend⟩ := hsol (B := G.forward D) (f := -bodySlice D hr) (P := P)
    hδ he (has.trans hsb.le) le_rfl (G.forward_smooth D).continuous.continuousOn hR.neg hP
  have ht (t) (hm : t ∈ Ioo s b) := tail_drift hH hh
    (hg t ⟨has.trans hm.1.le,hm.2.le⟩) (htail t hm) hr
  exact ⟨w,r,g,hw,hz _ (hend s (driftFactor H M) has hsb
    (fun t hm => (ht t hm).1) (fun t hm => (ht t hm).2))⟩

end NavierStokes.Remainder
