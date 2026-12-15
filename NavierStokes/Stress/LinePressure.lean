module

public import NavierStokes.Stress.LineProduct
import Mathlib.Tactic.Ring

@[expose] public section

namespace NavierStokes.Stress.Line

noncomputable section

open Set Smooth Filter Topology
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable (A : Axes E (Fin 2)) {K : Set E}

theorem stream_eq_potential (u : Smooth E) :
    stream A (A.d 1 u) = potential A.d 0 u := by
  funext i
  fin_cases i <;> simp [stream,potential,Fin.sum_univ_two,A.d_comm 0 1]

def normalTerm (u : Smooth E) :=
  let P := stream A (A.d 1 u)
  (1/4 : ℝ) • (P 1 * P 1 - P 0 * P 0)

theorem normalTerm_support {u : Smooth E} (hu : Supported K u) :
    Supported K (normalTerm A u) := by
  have hs (a : Smooth E) (ha : Supported K a) : a*a ∈ supportedFields K :=
    (tsupport_mul_subset_left (f := a.val) (g := a.val)).trans ha
  have h₀ : Supported K (stream A (A.d 1 u) 0) := (hu.d A 1).d A 1
  have h₁ : Supported K (stream A (A.d 1 u) 1) :=
    (supportedFields K).neg_mem ((hu.d A 1).d A 0)
  exact (supportedFields K).smul_mem _ ((supportedFields K).sub_mem (hs _ h₁) (hs _ h₀))

theorem force_vertical (u : Smooth E) :
    meanForce A.d (potential A.d 0 u) 1 =
      (1/2 : ℝ) • A.d 0 (stress A u) + A.d 1 (normalTerm A u) := by
  rw [← stream_eq_potential,meanForce_div A.d A.d_mul _ (stream_solenoidal A _)]
  simp only [Fin.sum_univ_two,stress,normalTerm,sq,map_add,map_sub,map_smul,
    mul_comm (stream A (A.d 1 u) 1) (stream A (A.d 1 u) 0)]
  module

def pressure (u v r s : Smooth E) :=
  -(s + (1/2 : ℝ) • A.d 0 r + normalTerm A u + normalTerm A v)

theorem pressure_support {u v r s : Smooth E} (hu : Supported K u) (hv : Supported K v)
    (hr : Supported K r) (hs : Supported K s) : Supported K (pressure A u v r s) := by
  apply (supportedFields K).neg_mem
  exact (supportedFields K).add_mem ((supportedFields K).add_mem
    ((supportedFields K).add_mem hs ((supportedFields K).smul_mem _ (hr.d A 0)))
      (normalTerm_support A hu)) (normalTerm_support A hv)

theorem cancel {g u v r s q : Smooth E}
    (hg : g = A.d 1 s - A.d 0 q)
    (h : stress A u + stress A v = 2*q + A.d 1 r) :
    g + meanForce A.d (potential A.d 0 u) 1 + meanForce A.d (potential A.d 0 v) 1 +
      A.d 1 (pressure A u v r s) = 0 := by
  have he : A.d 0 (stress A u) + A.d 0 (stress A v) =
      A.d 0 q + A.d 0 q + A.d 1 (A.d 0 r) := by
    rw [← map_add,h,two_mul,map_add,map_add,A.d_comm 0 1]
  rw [hg,force_vertical,force_vertical,pressure,map_neg,map_add,map_add,map_add,map_smul]
  rw [show A.d 0 (stress A v) = _ from eq_sub_of_add_eq' he]
  module

end
end NavierStokes.Stress.Line
