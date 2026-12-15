module

public import NavierStokes.Pressure.SegmentFTC
public import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Spatial divergence inverse modulo one fixed density

Interchanging the two fields cancels the terminal contribution by the
measure-preserving reflection y ↦ x+c-y. Only the initial contribution
remains, giving the datum minus its spatial mass times the density.
-/

@[expose] public section

namespace NavierStokes.Pressure

noncomputable section

open Set MeasureTheory Metric
open scoped ContDiff

variable {d : ℕ}

def sliceMass (f : SpaceTime d → ℝ) (t : ℝ) := ∫ y : Point d, f (t,y)

def density (ρ : Point d → ℝ) (z : SpaceTime d) : ℝ := ρ z.2

def solve (c : Point d) (r : ℝ) (ρ : Point d → ℝ) (f : SpaceTime d → ℝ) (i : Fin d) :
    SpaceTime d → ℝ := segment c r f (density ρ) i - segment c r (density ρ) f i

variable (c : Point d) (r : ℝ) {f g : SpaceTime d → ℝ} {ρ : Point d → ℝ}

theorem density_smooth (hρ : ContDiff ℝ ∞ ρ) : ContDiff ℝ ∞ (density ρ) :=
  hρ.comp contDiff_snd

theorem solve_smooth (hρ : ContDiff ℝ ∞ ρ) (hf : ContDiff ℝ ∞ f) (i : Fin d) :
    ContDiff ℝ ∞ (solve c r ρ f i) :=
  (segment_smooth c r hf (density_smooth hρ) i).sub
    (segment_smooth c r (density_smooth hρ) hf i)

theorem initial_term (f g : SpaceTime d → ℝ) (z : SpaceTime d) :
    (∫ y : Point d, term c f g z (y,0)) = f z * sliceMass g z.1 := by
  simp only [term, zero_smul, sub_zero, integral_const_mul, sliceMass]

theorem terminal_term (f g : SpaceTime d → ℝ) (z : SpaceTime d) (y : Point d) :
    term c f g z (y,1) = f (z.1,z.2 + c - y) * g (z.1,y) := by
  have h : z - ((0 : ℝ), y-c) = (z.1,z.2+c-y) := by
    apply Prod.ext
    · exact sub_zero _
    · change z.2 - (y-c) = z.2 + c - y
      rw [sub_sub_eq_add_sub]
  simp only [term, one_smul, h]

theorem terminal_swap (f g : SpaceTime d → ℝ) (z : SpaceTime d) :
    (∫ y : Point d, term c f g z (y,1)) = ∫ y : Point d, term c g f z (y,1) := by
  rw [← integral_sub_left_eq_self (fun y => term c f g z (y,1)) volume (z.2+c)]
  simp only [terminal_term, sub_sub_cancel, mul_comm]

theorem endpoint_integral (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hgs : ∀ y ∉ closedBall c r, ∀ t, g (t,y) = 0) (z : SpaceTime d) :
    divergence (segment c r f g) z = f z * sliceMass g z.1 -
      ∫ y : Point d, term c f g z (y,1) := by
  have hi (s : ℝ) : IntegrableOn (fun y => term c f g z (y,s)) (closedBall c r) :=
    ((term_smooth c hf hg).continuous.comp
      (continuous_const.prodMk (continuous_id.prodMk continuous_const))).continuousOn
        |>.integrableOn_compact (isCompact_closedBall _ _)
  have h (s : ℝ) : (∫ y in closedBall c r, term c f g z (y,s)) =
      ∫ y : Point d, term c f g z (y,s) :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by simp [term, hgs y hy]
  rw [segment_div c r hf hg, integral_sub (hi 0) (hi 1), h, h, initial_term]

theorem solve_div (hρ : ContDiff ℝ ∞ ρ) (hf : ContDiff ℝ ∞ f)
    (hρs : ∀ y ∉ closedBall c r, ρ y = 0)
    (hfs : ∀ y ∉ closedBall c r, ∀ t, f (t,y) = 0)
    (unit : (∫ y, ρ y) = 1) (z : SpaceTime d) :
    divergence (solve c r ρ f) z = f z - ρ z.2 * sliceMass f z.1 := by
  have hd := density_smooth hρ
  have h : divergence (solve c r ρ f) z =
      divergence (segment c r f (density ρ)) z - divergence (segment c r (density ρ) f) z := by
    unfold divergence solve
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [fderiv_sub ((segment_smooth c r hf hd i).differentiable (by simp) z)
      ((segment_smooth c r hd hf i).differentiable (by simp) z)]
    rfl
  have hunit : sliceMass (density ρ) z.1 = 1 := unit
  rw [h, endpoint_integral c r hf hd (fun y hy _ => hρs y hy),
    endpoint_integral c r hd hf hfs, terminal_swap c f (density ρ), hunit, mul_one, sub_sub_sub_cancel_right]
  rfl

end
end NavierStokes.Pressure
