module

public import NavierStokes.Layers.SharpGradient
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # Sharp estimate for the actual fast layer at separated frequencies -/

@[expose] public section
noncomputable section

open Set Filter
open scoped ContDiff Topology RealInnerProductSpace

namespace NavierStokes.Domain.SlipFamily

open Layers TubeWidth

variable {d : ℕ} {D : Domain d} {B : Set (Point d)} {J : Set ℝ} {ε κ : ℝ}
  (S : D.SlipFamily B (Ioo 0 ε) κ) (T : D.TubeWidth)

def lead : Family d := ∑ i, T.moving (S.amplitudeLift T i) (peel (S.n i) (-1))

theorem lead_ordered (hJ : IsCompact J) : T.Ordered J (S.lead T) :=
  Ordered.sum fun i => T.moving_ordered hJ (S.amplitudeLift_smooth T i)
    (S.amplitudeLift_tangent T i) (peel_mem (S.positive i) _)

def leadFast (s : T.Sample J) :=
  ∑ i, s.fast (S.amplitudeLift T i) (peel (S.n i) (-1))

theorem lead_gradient (hJ : IsCompact J) :
    Decays (fun s : T.Sample J => fderiv ℝ (S.lead T s.δ s.t) s.x - S.leadFast T s) := by
  apply (Decays.sum fun i => moving_gradient (T := T) hJ (S.amplitudeLift_smooth T i)
    (peel_mem (S.positive i) (-1))).congr
  intro s
  have h (i) := T.moving_ordered hJ (S.amplitudeLift_smooth T i)
    (S.amplitudeLift_tangent T i) (peel_mem (S.positive i) (-1))
  unfold lead leadFast
  rw [Finset.sum_apply,Finset.sum_apply,fderiv_sum
    (fun i _ => ((h i).spatial s.δ s.t).differentiable (by simp) _),Finset.sum_sub_distrib]

theorem leadFast_bound (hκ : 0 ≤ κ) (s : T.Sample J) :
    s.δ * s.z^2 * ‖S.leadFast T s‖ ≤ 24 * κ := by
  let a (i) := ‖(S.mode i).U s.t (T.foot s.x)‖
  have ha (i) := S.amplitude i s.t _ (T.foot_closure s.tube)
  have hk := separated_peel_sum S.positive S.separated a s.angle s.zpos.le hκ
    (fun _ => norm_nonneg _) ha
  have hd := s.pos
  apply (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity : 0 ≤ s.δ * s.z^2)).trans
  rw [Finset.mul_sum]
  apply le_trans _ hk
  apply Finset.sum_le_sum
  intro i _
  apply (mul_le_mul_of_nonneg_left (s.rank_norm _) (by positivity : 0 ≤ s.δ * s.z^2)).trans
  rw [norm_smul,norm_mul,Real.norm_of_nonneg (inv_nonneg.mpr hd.le),
    amplitudeLift,T.traceLift_wall _ (T.foot_mem s.tube)]
  unfold a
  apply le_of_eq
  field_simp

theorem lead_bound (hJ : IsCompact J) (hκ : 0 ≤ κ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : T.Sample J,
      s.δ * s.z^2 * ‖fderiv ℝ (S.lead T s.δ s.t) s.x‖ ≤ 24 * κ + C * s.δ := by
  obtain ⟨C,hC,hc⟩ := (S.lead_gradient T hJ).weight.weight.bounded
  refine ⟨C,hC,fun s => ?_⟩
  have h := hc s
  rw [smul_smul,← sq,norm_smul,Real.norm_of_nonneg (sq_nonneg _)] at h
  have hd := s.pos
  apply (mul_le_mul_of_nonneg_left (norm_le_norm_sub_add _ (S.leadFast T s))
    (by positivity : 0 ≤ s.δ * s.z^2)).trans
  rw [mul_add,mul_assoc s.δ (s.z^2),add_comm,mul_comm C]
  exact add_le_add (S.leadFast_bound T hκ s) (mul_le_mul_of_nonneg_left h hd.le)

end NavierStokes.Domain.SlipFamily
