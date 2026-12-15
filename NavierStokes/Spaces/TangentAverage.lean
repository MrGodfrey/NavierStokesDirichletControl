module

public import NavierStokes.Spaces.TangentEnergy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# H¹ estimate for an arbitrary smooth averaging amplitude
-/

@[expose] public section

open Set Metric MeasureTheory Filter NavierStokes.Pressure
open scoped RealInnerProductSpace ContDiff

namespace NavierStokes.Domain.TangentRadius

noncomputable section

variable {d : ℕ} {D : Domain d} (R : D.TangentRadius)
  {K : Point d → Point d → ℝ} {f : Point d → ℝ}

def sample (K : Point d → Point d → ℝ) (f : Point d → ℝ) (x y : Point d) :=
  K x y * f (R.phi y x)

def average (K : Point d → Point d → ℝ) (f : Point d → ℝ) (x : Point d) :=
  ∫ y in ballSet d, R.sample K f x y

theorem smooth_joint : ContDiff ℝ ∞ (Function.uncurry (fun x y => R.phi y x)) :=
  contDiff_fst.add ((R.smooth.comp contDiff_fst).smul contDiff_snd)

theorem sample_smooth (hK : ContDiff ℝ ∞ K.uncurry) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (R.sample K f).uncurry :=
  hK.mul (hf.comp R.smooth_joint)

theorem average_smooth (hK : ContDiff ℝ ∞ K.uncurry) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (R.average K f) :=
  ContDiff.parametric_integral (f := R.sample K f) ballCompact (Subset.refl _)
    ballCompact.measure_lt_top.ne (R.sample_smooth hK hf)

private theorem factors (hK : ContDiff ℝ ∞ K.uncurry) :
    ∃ C : ℝ, ∀ x ∈ D.carrier, ∀ y ∈ ballSet d,
      ‖K x y‖ + (‖K x y‖ * ‖fderiv ℝ (R.phi y) x‖ +
        ‖fderiv ℝ (fun w => K w y) x‖) ≤ C := by
  let b (p : Point d × Point d) := ‖K p.1 p.2‖ +
    (‖K p.1 p.2‖ * ‖fderiv ℝ (R.phi p.2) p.1‖ +
      ‖fderiv ℝ (fun w => K w p.2) p.1‖)
  have hb : Continuous b := hK.continuous.norm.add ((hK.continuous.norm.mul
    (param_deriv_smooth R.smooth_joint).continuous.norm).add
    (param_deriv_smooth hK).continuous.norm)
  obtain ⟨C,hC⟩ := (D.compact_closure.prod ballCompact).exists_bound_of_continuousOn
    hb.continuousOn
  refine ⟨C,fun x hx y hy => ?_⟩
  exact (le_abs_self (b (x,y))).trans (hC (x,y) ⟨subset_closure hx,hy⟩)

private theorem pointwise (hK : ContDiff ℝ ∞ K.uncurry) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {f : Point d → ℝ}, ContDiff ℝ ∞ f →
      ∀ x ∈ D.carrier, ∀ y ∈ ballSet d,
        ‖R.sample K f x y‖^2 ≤ C * traceEnergy f (R.phi y x) ∧
        ∀ i : Fin d, ‖fderiv ℝ (fun w => R.sample K f w y) x (axis i)‖^2 ≤
          C * traceEnergy f (R.phi y x) := by
  obtain ⟨A,hA⟩ := R.factors hK
  refine ⟨A^2,sq_nonneg _,fun {f} hf x hx y hy => ?_⟩
  let p := R.phi y x
  let B := Real.sqrt (traceEnergy f p)
  have hB : 0 ≤ B := Real.sqrt_nonneg _
  have h1 : ‖f p‖ ≤ B := Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))
  have h2 : ‖fderiv ℝ f p‖ ≤ B := Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg _))
  have hs (a : ℝ) (ha : ‖a‖ ≤ A * B) : ‖a‖^2 ≤ A^2 * traceEnergy f p := by
    apply (pow_le_pow_left₀ (norm_nonneg _) ha 2).trans
    rw [mul_pow,show B^2 = traceEnergy f p from Real.sq_sqrt (traceEnergy_nonneg f p)]
  have hb := hA x hx y hy
  constructor
  · apply hs
    rw [sample,norm_mul]
    exact mul_le_mul ((le_add_of_nonneg_right (by positivity)).trans hb) h1 (norm_nonneg _)
      ((by positivity : 0 ≤ ‖K x y‖ + _) |>.trans hb)
  intro i
  apply hs
  have hk : ContDiff ℝ ∞ (fun w => K w y) := hK.comp (contDiff_id.prodMk contDiff_const)
  have hφ := (R.smooth_phi y).differentiable (by simp) x
  have hd := hf.differentiable (by simp) p
  change ‖fderiv ℝ (fun w => K w y * (f ∘ R.phi y) w) x (axis i)‖ ≤ A * B
  rw [fderiv_fun_mul (hk.differentiable (by simp) x) (hd.comp x hφ)]
  simp only [add_apply,smul_apply,smul_eq_mul]
  rw [fderiv_comp x hd hφ,ContinuousLinearMap.comp_apply]
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_mul]
  apply le_trans _ (mul_le_mul_of_nonneg_right
    ((le_add_of_nonneg_left (norm_nonneg _)).trans hb) hB)
  rw [add_mul,mul_assoc,Function.comp_apply,mul_comm ‖f (R.phi y x)‖]
  have hn (a : Point d →L[ℝ] ℝ) : ‖a (axis i)‖ ≤ ‖a‖ := by
    simpa only [axis_norm,mul_one] using a.le_opNorm (axis i)
  refine add_le_add (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    (mul_le_mul (hn _) h1 (norm_nonneg _) (norm_nonneg _))
  apply ((fderiv ℝ f p).le_opNorm _).trans
  rw [mul_comm _ B]
  exact mul_le_mul h2 (by simpa only [axis_norm,mul_one] using
    (fderiv ℝ (R.phi y) x).le_opNorm (axis i)) (norm_nonneg _) hB


theorem average_bound (hK : ContDiff ℝ ∞ K.uncurry) :
    ∃ C : ℝ, ∀ {f : Point d → ℝ} {z z' : D.Jet ℝ}, D.Represents z f →
      D.Represents z' (R.average K f) → ‖z'‖ ≤ C * ‖z‖ := by
  obtain ⟨A,hA,h⟩ := R.pointwise hK
  let L := vol d * A * vol d * (2:ℝ)^d
  have hL : 0 ≤ L := by
    have : 0 < vol d := vol_pos
    unfold L
    positivity
  refine ⟨Real.sqrt (L + d * L), fun {f z z'} hf hz => ?_⟩
  have hs := R.sample_smooth hK hf.1
  have hv : ‖z'.fst‖^2 ≤ L * ‖z‖^2 := by
    rw [l2_norm_sq]
    refine le_trans (le_of_eq (integral_congr_ae ?_))
      (R.average_sq hf hs hA (fun x hx y hy => (h hf.1 x hx y hy).1))
    filter_upwards [hz.2.1] with x hx
    rw [hx]
    rfl
  have hd (i : Fin d) : ‖z'.snd i‖^2 ≤ L * ‖z‖^2 := by
    let g (x y : Point d) := fderiv ℝ (fun w => R.sample K f w y) x (axis i)
    have hg : ContDiff ℝ ∞ g.uncurry :=
      (param_deriv_smooth hs).clm_apply contDiff_const
    rw [l2_norm_sq]
    refine le_trans (le_of_eq (integral_congr_ae ?_))
      (R.average_sq hf hg hA (fun x hx y hy => (h hf.1 x hx y hy).2 i))
    filter_upwards [hz.2.2 i] with x hx
    rw [hx]
    unfold average
    rw [param_deriv_apply ballCompact hs]
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [WithLp.prod_norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2,mul_pow,
    Real.sq_sqrt (by positivity),add_mul,mul_assoc (d:ℝ)]
  apply add_le_add hv
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hd i)

end
end NavierStokes.Domain.TangentRadius
