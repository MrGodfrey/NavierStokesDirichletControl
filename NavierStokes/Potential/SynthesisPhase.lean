module

public import NavierStokes.Potential.SynthesisGeometry
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Differentiating the normalized sine and cosine potentials -/

@[expose] public section

open Set
open scoped ContDiff

noncomputable section

namespace NavierStokes.Domain

variable {d : ℕ} {D : Domain d} {x : Point d} {N : ℝ}
  {s c u v : Point d → ℝ} {l : Fin d}

theorem wallDiff_add (hu : ContDiffOn ℝ ∞ u (closure D.carrier))
    (hv : ContDiffOn ℝ ∞ v (closure D.carrier)) (hx : x ∈ closure D.carrier) (i : Fin d) :
    D.wallDiff i (u+v) x = D.wallDiff i u x + D.wallDiff i v x := by
  rw [wallDiff,fderivWithin_add (D.uniqueDiffOn_closure _ hx)
    (hu.differentiableOn (by simp) _ hx) (hv.differentiableOn (by simp) _ hx),add_apply]
  rfl

theorem wallDiff_smul (hu : ContDiffOn ℝ ∞ u (closure D.carrier))
    (hx : x ∈ closure D.carrier) (i : Fin d) (a : ℝ) :
    D.wallDiff i (a • u) x = a * D.wallDiff i u x := by
  rw [wallDiff,fderivWithin_const_smul (D.uniqueDiffOn_closure _ hx)
    (hu.differentiableOn (by simp) _ hx),smul_apply]
  rfl

def phaseAngle (N : ℝ) (l : Fin d) : Point d → ℝ := N • ⇑(EuclideanSpace.proj (𝕜 := ℝ) l)
def phaseSin (N : ℝ) (l : Fin d) : Point d → ℝ := Real.sin ∘ phaseAngle N l
def phaseCos (N : ℝ) (l : Fin d) : Point d → ℝ := Real.cos ∘ phaseAngle N l

structure PhasePair (D : Domain d) (N : ℝ) (l : Fin d) (s c : Point d → ℝ) : Prop where
  hs : ContDiff ℝ ∞ s
  hc : ContDiff ℝ ∞ c
  ds : ∀ x ∈ closure D.carrier, ∀ i, D.wallDiff i s x = N * c x * D.wallP i l x
  dc : ∀ x ∈ closure D.carrier, ∀ i, D.wallDiff i c x = -(N * s x * D.wallP i l x)
  circle : ∀ x, s x ^ 2 + c x ^ 2 = 1

theorem phase_pair (D : Domain d) (N : ℝ) (l : Fin d) :
    D.PhasePair N l (phaseSin N l) (phaseCos N l) := by
  have ha : ContDiff ℝ ∞ (phaseAngle N l) :=
    (EuclideanSpace.proj (𝕜 := ℝ) l).contDiff.const_smul N
  have hd (x) (hx : x ∈ closure D.carrier) (i : Fin d) :
      fderivWithin ℝ (phaseAngle N l) (closure D.carrier) x (D.wallAxis i x) =
        N * D.wallP i l x := by
    let L := EuclideanSpace.proj (𝕜 := ℝ) l
    rw [phaseAngle,fderivWithin_const_smul (D.uniqueDiffOn_closure _ hx)
      L.differentiableAt.differentiableWithinAt,smul_apply,
      L.hasFDerivAt.hasFDerivWithinAt.fderivWithin (D.uniqueDiffOn_closure _ hx)]
    rfl
  refine ⟨ha.sin,ha.cos,?_,?_,fun _ => Real.sin_sq_add_cos_sq _⟩
  · intro x hx i
    rw [phaseSin,Function.comp_def,wallDiff,fderivWithin_sin
      ((ha.differentiable (by simp) x).differentiableWithinAt) (D.uniqueDiffOn_closure _ hx),
      smul_apply,smul_eq_mul,hd x hx,phaseCos,Function.comp_apply]
    ring
  · intro x hx i
    rw [phaseCos,Function.comp_def,wallDiff,fderivWithin_cos
      ((ha.differentiable (by simp) x).differentiableWithinAt) (D.uniqueDiffOn_closure _ hx),
      smul_apply,smul_eq_mul,hd x hx,phaseSin,Function.comp_apply]
    ring

theorem PhasePair.quarter (h : D.PhasePair N l s c) : D.PhasePair N l c (-s) := by
  refine ⟨h.hc,h.hs.neg,?_,?_,?_⟩
  · intro x hx i
    rw [h.dc x hx,Pi.neg_apply]
    ring
  · intro x hx i
    rw [← neg_one_smul ℝ s,wallDiff_smul h.hs.contDiffOn hx,h.ds x hx]
    ring
  · intro x
    rw [Pi.neg_apply,neg_sq,add_comm,h.circle]

theorem PhasePair.first (h : D.PhasePair N l s c) (hN : N ≠ 0)
    (hu : ContDiffOn ℝ ∞ u (closure D.carrier)) (hx : x ∈ closure D.carrier) (i : Fin d) :
    D.wallDiff i (N⁻¹ • (s * u)) x =
      c x * u x * D.wallP i l x + N⁻¹ * s x * D.wallDiff i u x := by
  rw [wallDiff_smul (u := s*u) (h.hs.contDiffOn.mul hu) hx,wallDiff_mul h.hs.contDiffOn hu hx,h.ds x hx]
  field_simp
  ring

theorem PhasePair.second (h : D.PhasePair N l s c) (hN : N ≠ 0)
    (hu : ContDiffOn ℝ ∞ u (closure D.carrier)) (hx : x ∈ closure D.carrier) (i j : Fin d) :
    D.wallDiff j (D.wallDiff i (N⁻¹ • (s * u))) x =
      c x * (D.wallDiff j u x * D.wallP i l x + u x * D.wallDiff j (D.wallP i l) x +
        D.wallP j l x * D.wallDiff i u x) +
      s x * (N⁻¹ * D.wallDiff j (D.wallDiff i u) x -
        N * D.wallP j l x * u x * D.wallP i l x) := by
  have he : EqOn (D.wallDiff i (N⁻¹ • (s * u)))
      (c * u * D.wallP i l + N⁻¹ • (s * D.wallDiff i u)) (closure D.carrier) :=
    fun _ hy => (h.first hN hu hy i).trans (by
      simp only [Pi.add_apply,Pi.mul_apply,Pi.smul_apply,smul_eq_mul,mul_assoc])
  have hp := (D.wallP_smooth i l).contDiffOn (s := closure D.carrier)
  have hd := wallDiff_smooth hu i
  have hc := h.hc.contDiffOn (s := closure D.carrier)
  have hs := h.hs.contDiffOn (s := closure D.carrier)
  rw [wallDiff,fderivWithin_congr' he hx]
  change D.wallDiff j (c * u * D.wallP i l + N⁻¹ • (s * D.wallDiff i u)) x = _
  rw [wallDiff_add (u := c*u*D.wallP i l) (v := N⁻¹ • (s*D.wallDiff i u)) ((hc.mul hu).mul hp) ((hs.mul hd).const_smul N⁻¹) hx,
    wallDiff_mul (u := c*u) (hc.mul hu) hp hx,wallDiff_smul (u := s*D.wallDiff i u) (hs.mul hd) hx,
    wallDiff_mul hs hd hx,wallDiff_mul hc hu hx,h.dc x hx,h.ds x hx,Pi.mul_apply]
  field_simp
  ring

end NavierStokes.Domain
