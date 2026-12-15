module

public import NavierStokes.Pressure.Parametric
public import NavierStokes.Spaces.Domain
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Group.Integral

/-!
# Transport along a segment

The spatial divergence of (y-c) f(t,x-s(y-c)) g(t,y) is the negative
derivative in s of the scalar product. The parameter set is compact.
-/

@[expose] public section

namespace NavierStokes.Pressure

noncomputable section

open Set MeasureTheory Metric
open scoped ContDiff

variable {d : ℕ}

abbrev Param (d : ℕ) := Point d × ℝ

def params (c : Point d) (r : ℝ) : Set (Param d) := closedBall c r ×ˢ Icc 0 1

theorem compact_params (c : Point d) (r : ℝ) : IsCompact (params c r) :=
  (isCompact_closedBall c r).prod isCompact_Icc

def term (c : Point d) (f g : SpaceTime d → ℝ) (z : SpaceTime d) (p : Param d) : ℝ :=
  f (z - p.2 • ((0 : ℝ), p.1 - c)) * g (z.1,p.1)

def kernel (c : Point d) (f g : SpaceTime d → ℝ) (i : Fin d)
    (z : SpaceTime d) (p : Param d) : ℝ :=
  (p.1 - c) i * term c f g z p

def segment (c : Point d) (r : ℝ) (f g : SpaceTime d → ℝ) (i : Fin d) (z : SpaceTime d) :
    ℝ := ∫ p in params c r, kernel c f g i z p

def divergence (F : Fin d → SpaceTime d → ℝ) (z : SpaceTime d) : ℝ :=
  ∑ i, fderiv ℝ (F i) z (0, axis i)

variable (c : Point d) (r : ℝ) {f g : SpaceTime d → ℝ}
  (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)

theorem axes_sum (v : Point d) :
    (∑ i, v i • ((0 : ℝ), axis i)) = ((0 : ℝ),v) := by
  apply Prod.ext
  · simp [Prod.fst_sum]
  · rw [Prod.snd_sum]
    ext j
    change EuclideanSpace.proj j (∑ i, v i • axis i) = v j
    rw [map_sum]
    simp only [map_smul]
    change (∑ i, v i • axis i j) = v j
    simp [axis, PiLp.single_apply]

include hf hg

theorem term_smooth : ContDiff ℝ ∞ (term c f g).uncurry := by
  unfold Function.uncurry term
  fun_prop

theorem kernel_smooth (i : Fin d) : ContDiff ℝ ∞ (kernel c f g i).uncurry :=
  (((EuclideanSpace.proj i : Point d →L[ℝ] ℝ).contDiff).comp
    ((contDiff_fst.comp contDiff_snd).sub contDiff_const)).mul (term_smooth c hf hg)

theorem segment_smooth (i : Fin d) : ContDiff ℝ ∞ (segment c r f g i) :=
  ContDiff.parametric_integral (f := kernel c f g i) (compact_params c r)
    (Subset.refl _) (compact_params c r).measure_lt_top.ne (kernel_smooth c hf hg i)

theorem term_diff (p : Param d) : Differentiable ℝ (fun z => term c f g z p) :=
  ((term_smooth c hf hg).comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp)

theorem term_translation (z : SpaceTime d) (y : Point d) (s : ℝ) :
    HasDerivAt (fun t => term c f g z (y,t))
      (-(fderiv ℝ (fun x => term c f g x (y,s)) z (0,y-c))) s := by
  let v : SpaceTime d := (0,y-c)
  have h : HasDerivAt (fun t => z - (t-s) • v) (-v) s := by
    simpa only [one_smul] using (((hasDerivAt_id' s).sub_const s).smul_const v).const_sub z
  have he (t : ℝ) : term c f g (z - (t-s) • v) (y,s) = term c f g z (y,t) := by
    change f (z - (t-s) • v - s • v) * g ((z - (t-s) • v).1, y) = f (z - t • v) * g (z.1,y)
    rw [sub_sub, ← add_smul, sub_add_cancel]
    simp [v]
  have h' := ((term_diff c hf hg (y,s)) _).hasFDerivAt.comp_hasDerivAt s h
  simp only [Function.comp_def, he, sub_self, zero_smul, sub_zero, map_neg] at h'
  exact h'

theorem kernel_div (z : SpaceTime d) (p : Param d) :
    (∑ i, fderiv ℝ (fun x => kernel c f g i x p) z (0,axis i)) =
    fderiv ℝ (fun x => term c f g x p) z (0,p.1-c) := by
  let L := fderiv ℝ (fun x => term c f g x p) z
  calc
    _ = ∑ i, L ((p.1 - c) i • ((0 : ℝ),axis i)) := by
      apply Finset.sum_congr rfl
      intro i _
      unfold kernel
      rw [fderiv_const_mul (term_diff c hf hg p z), map_smul]
      rfl
    _ = _ := by rw [← map_sum, axes_sum]

end
end NavierStokes.Pressure
