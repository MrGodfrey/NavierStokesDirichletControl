module

public import NavierStokes.BoundaryDirection.WaveCollision
public import NavierStokes.BoundaryDirection.InnerOrder
public import NavierStokes.BoundaryDirection.ScalarOuter
import Mathlib.Tactic.Positivity

/-! # Quadratic localization for the full nonlinear portion of the inner layer -/

@[expose] public section

open Set Filter
open scoped ContDiff RealInnerProductSpace Topology
noncomputable section

namespace NavierStokes.BoundaryDirection.Blocks

open Domain Linear NormalWave NormalOuter Layers

variable {d : ℕ} {D : Domain d} {T : D.TubeWidth} {J : Set ℝ} {K : Set (Point d)}
    {k : ℕ} {M B δ : ℝ} {U : SpaceTime d → Point d} {ι : Type} [Fintype ι]
    {v : ι → Driver D J K}

theorem collision_regular (X : Blocks T k M B U v) (a : ι → Tone)
    (hk : 3 ≤ k) (hb : B ≤ 1) (hd : δ ∈ Ioc 0 1) :
    ContDiff ℝ ∞ (X.collision a δ) ∧ Quiet D J (X.collision a δ) := by
  have hZ : ContDiff ℝ ∞ (X.outer a δ) :=
    (X.outer_data a (l:=1) hk hb hd).1.velocity_smooth δ
  have hL := X.inner_regular a hd.1
  have hN := X.regular_nonlinear a hd.1
  exact ⟨interactions_smooth X.smooth hZ hL.1 hN.smooth,
    interactions_off X.smooth hZ hL.1 hN.smooth X.compact hL.2.1 hN.quiet⟩

theorem collision_bound (T : D.TubeWidth) (a : ι → Tone) (M : ℝ) :
    ∃ C c : ℝ, 0 ≤ C ∧ 0 < c ∧
      ∀ {J K k B U} {v : ι → Driver D J K} (X : Blocks T k M B U v),
      3 ≤ k → B ≤ 1 → ∀ δ ∈ Ioc (0:ℝ) 1, ∀ t, ∀ x ∈ D.carrier,
      ‖X.collision a δ (t,x)‖ ≤ C*B^2*δ⁻¹*envelope D c δ x := by
  obtain ⟨A,hA,hz⟩ := outer_bound T a M
  obtain ⟨C,c,hC,hc,hl⟩ := inner_order T a M
  obtain ⟨H,h,hH,hh,hq⟩ := heat_bound T a M
  have hp : 0 ≤ collisionCost A C H |M| c := by unfold collisionCost; positivity
  have he : 0 < min h (c/2) := by positivity
  refine ⟨_,_,hp,he,?_⟩
  intro J K k B U v X hk hb δ hd t x hx
  have hn := hd.1
  have h₀ : 0 ≤ collisionCost A C H |M| c*B^2*δ⁻¹ := by positivity
  by_cases ht : t ∈ J
  case neg =>
    rw [(X.collision_regular a hk hb hd).2 t ht x (subset_closure hx),norm_zero]
    exact mul_nonneg h₀ (Real.exp_pos _).le
  by_cases hu : x ∈ T.core
  case neg =>
    rw [X.collision_vanish a δ t hu,norm_zero]
    exact mul_nonneg h₀ (Real.exp_pos _).le
  let s : T.Sample J := ⟨δ,t,x,hd.1,hd.2,ht,hx,hu⟩
  have hZ : ContDiff ℝ ∞ (X.outer a δ) :=
    (X.outer_data a (l:=1) hk hb hd).1.velocity_smooth δ
  have hU := JetBound.space X.smooth ((X.bound t ht x (subset_closure hx)).lower
    (show 1 ≤ k by omega))
  obtain ⟨h₁,h₂,h₃⟩ := hz X hk hb s
  obtain ⟨h₄,h₅,h₆,h₇,h₈,h₉⟩ := hl X hk hb s
  have hm := zero_le_one.trans X.positive
  rw [collision,show (t,x) = (s.t,s.x) from rfl,interactions_apply X.smooth hZ
    (X.inner_regular a hn).1 (X.regular_nonlinear a hn).smooth s]
  rw [abs_of_nonneg hm] at h₀ ⊢
  refine (collision_ineq hA hC hm X.nonneg hH s.zpos.le hd hc (hq X hk hb s)
    hU.base (NormalOuter.jet_diff hU).base h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉).trans ?_
  exact s.envelope_le (p := (_,min h (c/2))) h₀ he

end NavierStokes.BoundaryDirection.Blocks
