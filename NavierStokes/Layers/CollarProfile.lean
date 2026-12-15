module

public import NavierStokes.Layers.CollarSpaceTime
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! # Primitives of tangential profiles in §4.1

The sign of the primitive is fixed by integration towards positive
infinity. Only the positive half-line carries the differential equation.
-/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

namespace NavierStokes.Domain

variable {d : ℕ} {D : Domain d} {z : ℝ} {y : Point d}

structure TailProfile (D : Domain d) where
  field : ℝ → Point d → Point d
  tail : ℝ → Point d → Point d
  smooth : ContDiff ℝ ∞ field.uncurry
  regular : ContDiff ℝ ∞ tail.uncurry
  tangent : ∀ z, 0 ≤ z → ∀ y ∈ frontier D.carrier, ⟪D.normal y,field z y⟫ = 0
  tail_tangent : ∀ z, 0 ≤ z → ∀ y ∈ frontier D.carrier, ⟪D.normal y,tail z y⟫ = 0
  radial : ∀ z, 0 < z → ∀ y ∈ frontier D.carrier,
    HasDerivAt (fun s => tail s y) (-(field z y)) z

theorem surfaceDiv_family {F : ℝ → Point d → Point d} (hf : ContDiff ℝ ∞ F.uncurry) :
    ContDiff ℝ ∞ (fun w : ℝ × Point d => D.surfaceDiv (F w.1) w.2) := by
  have h : ContDiff ℝ ∞ (Function.uncurry (fun w : ℝ × Point d => F w.1)) :=
    hf.comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)
  apply ContDiff.sum
  intro i _
  exact (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp
    ((h.fderiv contDiff_snd (by simp)).clm_apply ((D.wallAxis_smooth i).comp contDiff_snd))

namespace TailProfile

variable (P : D.TailProfile)

def Q (z : ℝ) := D.surfaceDiv (P.tail z)

theorem tail_smooth (z : ℝ) : ContDiff ℝ ∞ (P.tail z) :=
  P.regular.comp (contDiff_const (c := z) |>.prodMk contDiff_id)

theorem field_smooth (z : ℝ) : ContDiff ℝ ∞ (P.field z) :=
  P.smooth.comp (contDiff_const (c := z) |>.prodMk contDiff_id)

theorem Q_smooth : ContDiff ℝ ∞ P.Q.uncurry := surfaceDiv_family P.regular

theorem Q_deriv (hz : 0 < z) (hy : y ∈ frontier D.carrier) :
    HasDerivAt (fun s => P.Q s y) (-D.surfaceDiv (P.field z) y) z := by
  let f (i : Fin d) (s : ℝ) (x : Point d) := P.tail s x i
  let g (i : Fin d) (x : Point d) := (-1:ℝ) * P.field z x i
  have hf (i) : D.ScalarFamily (f i) := (contDiff_euclidean.mp P.regular i).contDiffOn
  have hg (i) : ContDiff ℝ ∞ (g i) :=
    contDiff_const.mul (contDiff_euclidean.mp (P.field_smooth z) i)
  have he (i) : EqOn (D.familyTimeDiff (f i) z) (g i) (frontier D.carrier) := by
    intro x hx
    apply ((hf i).hasDerivAt (frontier_subset_closure hx) z).unique
    have hh := (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt z
      (P.radial z hz x hx)
    simpa [g,f,Function.comp_def] using hh
  have hd (i : Fin d) : HasDerivAt (fun s => D.wallDiff i (f i s) y)
      (D.wallDiff i (g i) y) z := by
    rw [← wallDiff_congr ((hf i).dt.spatial z) (hg i).contDiffOn (he i) i hy]
    exact (hf i).diff_hasDerivAt (frontier_subset_closure hy) i z
  have hs : D.surfaceDiv (fun x => (-1:ℝ) • P.field z x) y = -D.surfaceDiv (P.field z) y := by
    rw [D.surfaceDiv_smul _ ((P.field_smooth z).differentiable (by simp) y),neg_one_mul]
  rw [← hs,D.surfaceDiv_wallDiff (b := fun x => (-1:ℝ) • P.field z x) (frontier_subset_closure hy)
    (((P.field_smooth z).differentiable (by simp) y).const_smul (-1:ℝ))]
  apply (HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => hd i)).congr_of_eventuallyEq
  exact Eventually.of_forall fun s => D.surfaceDiv_wallDiff (frontier_subset_closure hy)
    ((P.tail_smooth s).differentiable (by simp) y)

theorem tail_integral (hz : 0 ≤ z) (hy : y ∈ frontier D.carrier)
    (hi : IntegrableOn (fun s => P.field s y) (Ioi z))
    (ht : Tendsto (fun s => P.tail s y) atTop (𝓝 0)) :
    (∫ s in Ioi z, P.field s y) = P.tail z y := by
  have hc : Continuous (fun s => P.tail s y) :=
    P.regular.continuous.comp (continuous_id.prodMk (continuous_const (y := y)))
  have h := integral_Ioi_of_hasDerivAt_of_tendsto hc.continuousWithinAt
    (fun _ hs => P.radial _ (lt_of_le_of_lt hz hs) _ hy) hi.neg ht
  simpa [integral_neg] using h

theorem Q_integral (hz : 0 ≤ z) (hy : y ∈ frontier D.carrier)
    (hi : IntegrableOn (fun s => D.surfaceDiv (P.field s) y) (Ioi z))
    (ht : Tendsto (fun s => P.Q s y) atTop (𝓝 0)) :
    (∫ s in Ioi z, D.surfaceDiv (P.field s) y) = P.Q z y := by
  have hc : Continuous (fun s => P.Q s y) :=
    P.Q_smooth.continuous.comp (continuous_id.prodMk (continuous_const (y := y)))
  have h := integral_Ioi_of_hasDerivAt_of_tendsto hc.continuousWithinAt
    (fun _ hs => P.Q_deriv (lt_of_le_of_lt hz hs) hy) hi.neg ht
  simpa [integral_neg] using h

end TailProfile
end NavierStokes.Domain
