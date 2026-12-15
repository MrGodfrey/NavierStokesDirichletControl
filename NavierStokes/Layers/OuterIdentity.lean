module

public import NavierStokes.Layers.OuterAlgebra
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module

/-! # Exact outer identity on the physical clock -/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
noncomputable section

namespace NavierStokes.Layers

open Domain Domain.TubeWidth

variable {d : ℕ} {J K : Type} {ε κ t θ : ℝ}

variable {D : Domain d} {B : Set (Point d)} {δ : ℝ} {x : Point d}
  {I M N : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype M] [Fintype N]
  {a : FourierSum d I} {b : FourierSum d J} {b₁ : FourierSum d K}
  {b₂ : FourierSum d M} {U Z : Flow d} {hU : ContDiff ℝ ∞ U.uncurry}
  {hZ : ContDiff ℝ ∞ Z.uncurry}
  (C : Cancellation D ε (a.pair U hU))
  (E : Cancellation D ε (orderZero a b C.c U Z hU hZ))

def outerDrift (v : FourierSum d I) (Z : Flow d) (k : FourierSum d N) (δ : ℝ) :=
  δ • (v.run δ + Z) + δ^2 • k.run δ

def outerRate (v : FourierSum d I) (Z : Flow d) (k : FourierSum d N) (δ t : ℝ) (x : Point d) :=
  slowRate v.g v.F δ t x + deriv (fun s => Z s x) t + δ • slowRate k.g k.F δ t x

def mixedPressure (δ : ℝ) := δ⁻¹ • C.potential δ + E.potential δ

theorem mixedPressure_smooth (δ : ℝ) : ContDiff ℝ ∞ (mixedPressure C E δ).uncurry :=
  ((C.smooth δ).const_smul δ⁻¹).add (E.smooth δ)

theorem orderZero_run (δ t : ℝ) :
    (orderZero a b C.c U Z hU hZ).run δ t =
      mixed (b.run δ t) (U t) + mixed (a.run δ t) (C.c.run δ t + Z t) := by
  rw [orderZero,FourierSum.run,FourierSum.eval_append,FourierSum.eval_pair,
    FourierSum.eval_cross,FourierSum.eval_append,FourierSum.eval_single]
  rfl

theorem outerDrift_smooth (v : FourierSum d I) (hZ : ContDiff ℝ ∞ Z.uncurry)
    (k : FourierSum d N) (δ : ℝ) : ContDiff ℝ ∞ (outerDrift v Z k δ).uncurry :=
  (((v.run_smooth δ).add hZ).const_smul δ).add ((k.run_smooth δ).const_smul (δ^2))

private theorem clock_identity (hδ : 0 < δ) (v w k p q a b : Point d) :
    δ • (v + (δ^2)⁻¹ • (p - a) + w) + δ^2 • (k + (δ^2)⁻¹ • (q - b)) =
    δ • (v + w + δ • k) + (δ⁻¹ • p + q) - (δ⁻¹ • a + b) := by
  have hd : δ * (δ^2)⁻¹ = δ⁻¹ := by rw [sq,mul_inv,← mul_assoc,mul_inv_cancel₀ hδ.ne',one_mul]
  rw [smul_add,smul_add,smul_smul,hd,smul_add (δ^2),smul_inv_smul₀ (pow_ne_zero _ hδ.ne')]
  module

theorem outerDrift_deriv (hδ : 0 < δ) (t : ℝ) (x : Point d) :
    deriv (fun s => outerDrift C.c Z E.c δ s x) t =
      δ • outerRate C.c Z E.c δ t x + gradient (mixedPressure C E δ t) x -
      (δ⁻¹ • mixed (a.run δ t) (U t) x +
        (mixed (b.run δ t) (U t) x + mixed (a.run δ t) (C.c.run δ t + Z t) x)) := by
  have hd := (ReturnMotion.time_partial (hZ.differentiable (by simp) (t,x))).differentiableAt
  have hv := (((C.rate δ t x).add hd.hasDerivAt).const_smul δ).add
    ((E.rate δ t x).const_smul (δ^2))
  have hp : ContDiff ℝ ∞ (C.potential δ t) := flow_slice (C.smooth δ) t
  have hp' : ContDiff ℝ ∞ (δ⁻¹ • C.potential δ t) := hp.const_smul δ⁻¹
  have hq := flow_slice (E.smooth δ) t
  have hg : gradient (mixedPressure C E δ t) x =
      δ⁻¹ • gradient (C.potential δ t) x + gradient (E.potential δ t) x := by
    change gradient (δ⁻¹ • C.potential δ t + E.potential δ t) x = _
    rw [gradient,fderiv_add (hp'.differentiable (by simp) x) (hq.differentiable (by simp) x),
      fderiv_const_smul (hp.differentiable (by simp) x),map_add,map_smul]
    rfl
  rw [hg,outerRate,← clock_identity hδ]
  rw [orderZero_run (hZ := hZ) (b := b) C,Pi.add_apply] at hv
  have he : (a.pair U hU).run δ t = mixed (a.run δ t) (U t) :=
    FourierSum.eval_pair _ _ _ _
  rw [he] at hv
  exact hv.deriv

def outerResidual (D : Domain d) (U : Flow d) (a : FourierSum d I) (b : FourierSum d J)
    (b₁ : FourierSum d K) (b₂ : FourierSum d M) (c : FourierSum d I) (Z : Flow d)
    (c₂ : FourierSum d N) (δ t : ℝ) (x : Point d) :=
  outerError D δ (outerRate c Z c₂ δ t x) (a.run δ t) (b.run δ t)
    (b₁.run δ t + δ • b₂.run δ t) (U t) (c.run δ t + Z t) (c₂.run δ t) x

theorem outer_identity (H : Exterior D B ε (outerZ a b b₁ b₂))
    {p : ℝ → Point d → ℝ} (hp : ContDiff ℝ ∞ (p t)) (hδ : 0 < δ) (hx : x ∈ D.carrier) :
    D.pointNS (outerY U a b b₁ b₂ C.c Z E.c δ)
      (H.pressure δ + p - mixedPressure C E δ) t x =
    D.pointNS (outerZ a b b₁ b₂ δ) (H.pressure δ) t x +
      D.pointNS U p t x + δ • outerResidual D U a b b₁ b₂ C.c Z E.c δ t x := by
  have he : outerY U a b b₁ b₂ C.c Z E.c δ =
      outerZ a b b₁ b₂ δ + U + outerDrift C.c Z E.c δ := add_assoc _ _ _
  rw [he]
  refine pointNS_expansion (H.field δ) hU (outerDrift_smooth C.c hZ E.c δ)
    (flow_slice (H.pressure_smooth δ) t) hp (flow_slice (mixedPressure_smooth C E δ) t)
    hx (flow_slice (a.run_smooth δ) t) (flow_slice (b.run_smooth δ) t)
    (e := b₁.run δ t + δ • b₂.run δ t)
    ((flow_slice (b₁.run_smooth δ) t).add ((flow_slice (b₂.run_smooth δ) t).const_smul δ))
    (v := C.c.run δ t + Z t) ((flow_slice (C.c.run_smooth δ) t).add (flow_slice hZ t))
    (flow_slice (E.c.run_smooth δ) t) hδ ?_ ?_ (outerDrift_deriv C E hδ t x)
  · simp only [outerZ,Pi.add_apply,Pi.smul_apply,smul_add,smul_smul,sq,add_assoc]
  · simp only [outerDrift,Pi.add_apply,Pi.smul_apply,smul_add,smul_smul,sq]

end NavierStokes.Layers
