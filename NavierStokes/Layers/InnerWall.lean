module

public import NavierStokes.Layers.InnerClose
public import NavierStokes.Layers.OuterMomentTrace
import Mathlib.Tactic.Module

/-! # Exact wall cancellation through the second correction -/

@[expose] public section
noncomputable section

open Set Filter
open scoped ContDiff Topology RealInnerProductSpace

namespace NavierStokes.Layers

open Domain Domain.TubeWidth

variable {d : ℕ} {D : Domain d} {ε : ℝ} {I : Type} [Fintype I]

theorem run_tangent {c : FourierSum d I} (hc : D.OuterTangent ε c)
    (δ : ℝ) {t : ℝ} (ht : t ∈ Icc 0 ε) {x : Point d} (hx : x ∈ frontier D.carrier) :
    wallProjection (D.normalExtension x) (c.eval t (t/δ^2) x) = c.eval t (t/δ^2) x := by
  rw [wallProjection_apply,D.normalExtension_eq hx,FourierSum.eval,inner_sum]
  simp only [real_inner_smul_right,fun i => (hc i).2 t ht |>.2 x hx,mul_zero,
    Finset.sum_const_zero,zero_smul,sub_zero]

end NavierStokes.Layers

namespace NavierStokes.Domain.SlipFamily

open Layers TubeWidth

variable {d : ℕ} {D : Domain d} {B : Set (Point d)} {ε κ t : ℝ} {x : Point d}
    (S : D.SlipFamily B (Ioo 0 ε) κ) (T : D.TubeWidth)
    (A : ∀ i, (S.mode i).Ambient)

theorem principal_wall (t θ : ℝ) (hx : x ∈ frontier D.carrier) :
    (S.principal T).trace t θ x = -(S.carrierModes A).eval t θ x := by
  simp only [principal,Roster.trace,Roster.sheet,carrierModes,cosineModes,FourierSum.eval,
    amplitudeLift,T.traceLift_wall _ hx,fun i => (A i).eq t (frontier_subset_closure hx),
    peel_wall,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp [wave]

theorem carrier_parallel : WallParallel D ε (modes (S.carrierModes A)) := by
  intro t _ x hx z θ
  simp only [modes,carrierModes,cosineModes,FourierSum.eval,inner_sum,real_inner_smul_right]
  apply Finset.sum_eq_zero
  intro i _
  rw [← (A i).eq t (frontier_subset_closure hx),((S.mode i).generated.spatial t).tangent _ hx,mul_zero]

variable {J M N : Type} [Fintype J] [Fintype M] [Fintype N]
    {R : Roster d ε J} {V : Roster d ε M} {b c : FourierSum d (Fin S.count)}
    {b₁ : FourierSum d J} {b₂ : FourierSum d M} {c₂ : FourierSum d N} {Z U : Flow d}

theorem fast_wall (hb : (S.principal T).Linked D b)
    (hk : R.Linked D b₁) (hm : V.Linked D b₂)
    (hc : D.OuterTangent ε c) (hc₂ : D.OuterTangent ε c₂)
    (ha : (b₂.append c₂).Active ε)
    (hR : ∀ t ∈ Icc 0 ε, ∀ x ∈ frontier D.carrier, ∀ θ, R.trace t θ x =
      -wallProjection (D.normalExtension x) (b.eval t θ x) - U t x)
    (hV : ∀ t θ, ∀ x ∈ frontier D.carrier,
      V.trace t θ x + wallProjection (D.normalExtension x) ((b₁.append c).eval t θ x) +
        Z t x = 0)
    {δ : ℝ} (hδ : 0 < δ) (ht : t ∈ Icc 0 ε) (hx : x ∈ frontier D.carrier) :
    outerY U (S.carrierModes A) b b₁ b₂ c Z c₂ δ t x +
      S.fastLayer T (slowLayer T R V (lastLayer D (b₂.append c₂) ha)) δ t x = 0 := by
  have h₀ := (S.principal T).wall_link T hb δ ht hx
  rw [S.principal_wall T A _ _ hx] at h₀
  change S.lead T δ t x + _ = -(S.carrierModes A).run δ t x + _ at h₀
  have h₁ := R.wall_link T hk δ ht hx
  rw [hR t ht x hx] at h₁
  have h₂ := V.wall_link T hm δ ht hx
  have h₃ := hV t (t/δ^2) x hx
  rw [FourierSum.eval_append,Pi.add_apply,map_add,run_tangent hc δ ht hx] at h₃
  have h₄ := lastLayer_wall T (b₂.append c₂) ha δ t hx
  rw [FourierSum.run,FourierSum.eval_append,Pi.add_apply,map_add,run_tangent hc₂ δ ht hx] at h₄
  rw [show V.trace t (t/δ^2) x = _ from eq_sub_of_add_eq (eq_neg_of_add_eq_zero_left h₃)] at h₂
  simp only [outerY,outerZ,fastLayer,slowLayer,supplement,Pi.add_apply,Pi.smul_apply,
    eq_sub_of_add_eq h₀,eq_sub_of_add_eq h₁,eq_sub_of_add_eq h₂,h₄,smul_sub,
    smul_add,inv_smul_smul₀ hδ.ne']
  simp only [FourierSum.run]
  module

end NavierStokes.Domain.SlipFamily
