module

public import NavierStokes.BoundaryDirection.TrialPressure
public import NavierStokes.Stress.OscPressure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Classical identity for the linearized flux of a solenoidal field. -/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ContDiff RealInnerProductSpace
noncomputable section

namespace NavierStokes.Linear.Boundary

open Domain Strong

variable {d : ℕ} {D : Domain d} {G : Background d} {a b t s h δ K R S M : ℝ}

open BoundaryDirection Pressure Stress NormalWave

variable {A : Background d} {x : Point d}

theorem conv_classical (A : Background d) (hv : Piola.div (G.slice t) x = 0) :
    convV G.field A.field (t,x) = fderiv ℝ (A.slice t) x (G.slice t x) := by
  rw [Piola.div,Piola.tr_eq_sum] at hv
  have he (j : Fin d) : partialV j (fluxV G.field A.field j) (t,x) =
      G.slice t x j • fderiv ℝ (A.slice t) x (axis j) +
        (fderiv ℝ (G.slice t) x (axis j)) j • A.slice t x := by
    apply PiLp.ext
    intro i
    rw [partialV_flux]
    rfl
  unfold convV
  simp only [he,Finset.sum_add_distrib,← Finset.sum_smul,hv,zero_smul,add_zero]
  conv_rhs => rw [← sum_axis (G.slice t x),map_sum]
  simp only [map_smul]

theorem counter_classical (hv : D.SmoothSolenoidal (G.slice t))
    (ha : Piola.div (A.slice t) x = 0) (hx : x ∈ D.carrier) :
    -counter G A (t,x) = Osc.heat D A.slice t x + Osc.mixed G.slice A.slice t x := by
  rw [counter,Pi.sub_apply,Pi.sub_apply,Pi.add_apply,lapV_eq A t hx,
    conv_classical A (Osc.solenoidal_div hv hx),conv_classical G ha,Remainder.time_rate A t x,
    Osc.heat,Osc.mixed]
  abel

theorem point_expansion {U : Osc.Field d} {p : Osc.Scalar d} (hu : Osc.Regular U)
    (hv : D.SmoothSolenoidal (G.slice t))
    (ha : Piola.div (A.slice t) x = 0) (hx : x ∈ D.carrier) :
    D.pointNS (G.slice+U+A.slice) p t x - D.pointNS (G.slice+U) 0 t x =
      -counter G A (t,x) + gradient (p t) x +
        fderiv ℝ ((U+A.slice) t) x ((U+A.slice) t x) - fderiv ℝ (U t) x (U t x) := by
  have hg : Osc.Regular G.slice := G.smooth
  have hA : Osc.Regular A.slice := A.smooth
  have hi := Osc.regular_add hg hu
  rw [Osc.pointNS_eq,Osc.pointNS_eq,Osc.heat_add_field hi hA t hx,
    Osc.transport_add hi hA,counter_classical hv ha hx]
  change _ = _ + Osc.transport (U+A.slice) t x - Osc.transport U t x
  rw [Osc.transport_add hu hA]
  have h0 : gradient ((0 : Osc.Scalar d) t) x = 0 := by simp [gradient]
  rw [h0]
  simp only [Osc.mixed,Pi.add_apply,fderiv_add ((G.slice_smooth t).differentiable (by simp) x)
    ((hu.slice t).differentiable (by simp) x),add_apply,map_add]
  abel

end NavierStokes.Linear.Boundary
