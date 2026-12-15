module

public import NavierStokes.Stokes.PressureLift

/-! # Pressure reconstruction from a functional annihilating solenoidal test fields -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter InnerProductSpace
open scoped RealInnerProductSpace

namespace NavierStokes.Domain

variable {d : ℕ} [NeZero d] (D : Domain d)

def recoverPressure : StrongDual ℝ D.H10Graph →L[ℝ] D.MeanZero :=
  (toDual ℝ D.MeanZero).symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L
    (ContinuousLinearMap.compL ℝ D.MeanZero D.H10Graph ℝ).flip D.divLift

theorem recoverPressure_pairing (F : StrongDual ℝ D.H10Graph) (q : D.MeanZero) :
    ⟪D.recoverPressure F,q⟫ = F (D.divLift q) :=
  toDual_symm_apply (y := F ∘L D.divLift)

theorem recoverPressure_bound (F : StrongDual ℝ D.H10Graph) :
    ‖D.recoverPressure F‖ ≤ ‖D.divLift‖ * ‖F‖ := by
  rw [mul_comm]
  exact ((toDual ℝ D.MeanZero).symm.norm_map (F ∘L D.divLift)).trans_le
    (F.opNorm_comp_le D.divLift)

theorem recoverPressure_spec (F : StrongDual ℝ D.H10Graph)
    (h : ∀ v : D.VGraph, F (D.vToDirichlet v) = 0) (z : D.H10Graph) :
    F z = ⟪D.recoverPressure F,D.divergence z⟫ := by
  rw [D.recoverPressure_pairing,← sub_eq_zero,← map_sub]
  have h0 : z - D.divLift (D.divergence z) ∈ D.divergence.ker := by
    change D.divergence (z - D.divLift (D.divergence z)) = 0
    rw [map_sub,D.divergence_divLift,sub_self]
  rw [D.divergence_ker] at h0
  obtain ⟨v,hv⟩ := h0
  rw [← hv]
  exact h v

theorem divergence_integral (p : D.MeanZero) (z : D.H10Graph) :
    ⟪p,D.divergence z⟫ = ∫ x, p.val x * Gauss.weakDiv D z.val.snd x ∂D.bulk := by
  change ⟪p.val,(D.divergence z).val⟫ = _
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [D.divergence_ae z] with x hx
  rw [hx,real_inner_comm]
  simp

theorem recoverPressure_integral (F : StrongDual ℝ D.H10Graph)
    (h : ∀ v : D.VGraph, F (D.vToDirichlet v) = 0) (z : D.H10Graph) :
    F z = ∫ x, (D.recoverPressure F).val x * Gauss.weakDiv D z.val.snd x ∂D.bulk := by
  exact (D.recoverPressure_spec F h z).trans (D.divergence_integral _ z)

theorem recoverPressure_unique (F : StrongDual ℝ D.H10Graph) (p : D.MeanZero)
    (hp : ∀ z : D.H10Graph, F z = ⟪p,D.divergence z⟫) : p = D.recoverPressure F := by
  apply ext_inner_right ℝ
  intro q
  rw [D.recoverPressure_pairing,hp,D.divergence_divLift]

end NavierStokes.Domain
