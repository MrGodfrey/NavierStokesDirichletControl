module

public import NavierStokes.Layers.SharpLeading
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # The two pointwise Hardy bounds of §6.1, uniform in the active amplitudes -/

@[expose] public section
noncomputable section

open Set Filter
open scoped ContDiff Topology RealInnerProductSpace

namespace NavierStokes.Domain.SlipFamily

open Layers TubeWidth

variable {d : ℕ} {D : Domain d} {B : Set (Point d)} {J : Set ℝ} {ε κ : ℝ}
  (S : D.SlipFamily B (Ioo 0 ε) κ) (T : D.TubeWidth) {K : Family d}

def fastLayer (K : Family d) (δ : ℝ) := δ⁻¹ • S.lead T δ + K δ

theorem fastLayer_regular (hJ : IsCompact J) (hK : T.Ordered J K) :
    T.Regular (S.fastLayer T K) := by
  have h := S.lead_ordered T hJ
  exact Regular.add (L := fun δ => δ⁻¹ • S.lead T δ)
    ⟨fun δ => (contDiff_const (c := δ⁻¹)).smul (h.smooth δ),
      fun δ t x hx => by simp [h.off _ _ _ hx]⟩ hK.toRegular

theorem fastLayer_speed (hJ : IsCompact J) (hK : T.Ordered J K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : T.Sample J,
      s.δ * (‖S.fastLayer T K s.δ s.t s.x‖ + Metric.infDist s.x (frontier D.carrier) *
        ‖fderiv ℝ (S.fastLayer T K s.δ s.t) s.x‖) ≤ C := by
  obtain ⟨C,hC,hc⟩ := ((S.lead_ordered T hJ).add hK.delta).size.bounded
  refine ⟨C,hC,fun s => ?_⟩
  have he : S.lead T s.δ s.t + s.δ • K s.δ s.t = s.δ • S.fastLayer T K s.δ s.t := by
    rw [fastLayer,Pi.add_apply,Pi.smul_apply,smul_add,smul_inv_smul₀ s.pos.ne']
  have h := (le_abs_self _).trans (hc s)
  have hi := ((S.fastLayer_regular T hJ hK).spatial s.δ s.t).differentiable (by simp) s.x
  simp only [Pi.add_apply,Pi.smul_apply] at h
  have he₁ : S.lead T s.δ s.t s.x + s.δ • K s.δ s.t s.x = s.δ • S.fastLayer T K s.δ s.t s.x :=
    congrFun he s.x
  rw [he₁,norm_smul,Real.norm_of_nonneg s.pos.le,he,fderiv_const_smul hi,
    norm_smul,Real.norm_of_nonneg s.pos.le] at h
  apply le_trans _ h
  rw [mul_add,mul_left_comm s.δ (Metric.infDist _ _)]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right s.pos.le) (mul_nonneg s.pos.le (norm_nonneg _)))

theorem fastLayer_gradient (hJ : IsCompact J) (hκ : 0 ≤ κ) (hK : T.Ordered J K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : T.Sample J,
      Metric.infDist s.x (frontier D.carrier)^2 *
        ‖fderiv ℝ (S.fastLayer T K s.δ s.t) s.x‖ ≤ 24 * κ + C * s.δ := by
  obtain ⟨C,hC,hc⟩ := S.lead_bound T hJ hκ
  obtain ⟨M,hM,hm⟩ := hK.scaled_gradient.weight.weight.bounded
  refine ⟨C+M,add_nonneg hC hM,fun s => ?_⟩
  have h := hm s
  rw [smul_smul,← sq,norm_smul,Real.norm_of_nonneg (sq_nonneg _),norm_smul,
    Real.norm_of_nonneg s.pos.le] at h
  have hw := ((S.lead_ordered T hJ).spatial s.δ s.t).differentiable (by simp) s.x
  have hk := (hK.spatial s.δ s.t).differentiable (by simp) s.x
  have hn := pow_le_pow_left₀ Metric.infDist_nonneg (T.infDist_le_depth s.tube s.inside) 2
  apply (mul_le_mul_of_nonneg_right hn (norm_nonneg _)).trans
  rw [fastLayer,Pi.add_apply,Pi.smul_apply,fderiv_add (hw.const_smul _) hk,fderiv_const_smul hw]
  apply (mul_le_mul_of_nonneg_left (norm_add_le _ _) (sq_nonneg _)).trans
  rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr s.pos.le),s.depth_eq,mul_add,add_mul C,
    ← add_assoc]
  apply add_le_add
  · convert hc s using 1
    have := s.pos
    field_simp
  · exact (le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_right h s.pos.le)

theorem fastLayer_bounds (hJ : IsCompact J) (hκ : 0 ≤ κ) (hK : T.Ordered J K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ t ∈ J, ∀ x ∈ D.carrier,
      δ * (‖S.fastLayer T K δ t x‖ + Metric.infDist x (frontier D.carrier) *
        ‖fderiv ℝ (S.fastLayer T K δ t) x‖) ≤ C ∧
      Metric.infDist x (frontier D.carrier)^2 *
        ‖fderiv ℝ (S.fastLayer T K δ t) x‖ ≤ 24 * κ + C * δ := by
  obtain ⟨C,hC,hc⟩ := S.fastLayer_speed T hJ hK
  obtain ⟨M,hM,hm⟩ := S.fastLayer_gradient T hJ hκ hK
  refine ⟨max C M,hC.trans (le_max_left _ _),fun δ hδ h1 t ht x hx => ?_⟩
  by_cases hu : x ∈ T.core
  · let s : T.Sample J := ⟨δ,t,x,hδ,h1,ht,hx,hu⟩
    exact ⟨(hc s).trans (le_max_left ..),(hm s).trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right (le_max_right ..) hδ.le))⟩
  have hr := S.fastLayer_regular T hJ hK
  simp only [hr.off _ _ _ hu,hr.gradient_off _ _ hu,norm_zero,mul_zero,add_zero]
  constructor <;> positivity

end NavierStokes.Domain.SlipFamily
