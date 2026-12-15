module

public import NavierStokes.BoundaryDirection.Testing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # High-order cancellation for antiperiodic amplitudes

Differentiate the tested integral with respect to a constant phase shift.
One integration by parts trades this derivative for δ² times a slow time
derivative. Antiperiodicity then bounds the integral by its phase derivative. -/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ContDiff RealInnerProductSpace
noncomputable section

namespace NavierStokes.BoundaryDirection

open Domain Linear Linear.Smoothing Real

variable {d : ℕ} {D : Domain d} {G : Background d} {a b p q s t h δ B M σ : ℝ}
  {R : ℝ → ℝ → Point d → Point d} {k : ℕ}


namespace Odd

variable {F : ℝ → ℝ → ℝ}

def dt (F : ℝ → ℝ → ℝ) (t θ : ℝ) := deriv (fun u => F u θ) t

theorem dt_smooth (hf : ContDiff ℝ ∞ F.uncurry) : ContDiff ℝ ∞ (dt F).uncurry :=
  (Pressure.param_deriv_smooth hf).clm_apply (contDiff_const (c := (1:ℝ)))

def shift (F : ℝ → ℝ → ℝ) (δ θ t : ℝ) := F t (t/δ^2+θ)

def test (a b δ : ℝ) (F : ℝ → ℝ → ℝ) (θ : ℝ) :=
  ∫ t in Icc a b, shift F δ θ t

theorem shift_smooth (hf : ContDiff ℝ ∞ F.uncurry) (δ : ℝ) :
    ContDiff ℝ ∞ (shift F δ).uncurry :=
  hf.comp (contDiff_snd.prodMk ((contDiff_snd.div_const _).add contDiff_fst))

theorem shift_deriv (hf : ContDiff ℝ ∞ F.uncurry) (hd : 0 < δ) (θ t : ℝ) :
    deriv (fun u => shift F δ u t) θ =
      δ^2 * (deriv (shift F δ θ) t - shift (dt F) δ θ t) := by
  let L := fderiv ℝ F.uncurry (t,t/δ^2+θ)
  have H := (hf.differentiable (by simp) (t,t/δ^2+θ)).hasFDerivAt
  have h₁ : HasDerivAt (fun u => shift F δ u t) (L (0,1)) θ :=
    H.comp_hasDerivAt (l := F.uncurry) (f := fun u => (t,t/δ^2+u)) θ ((hasDerivAt_const θ t).prodMk
      ((hasDerivAt_id' θ).const_add (t/δ^2)))
  have h₂ : HasDerivAt (shift F δ θ) (L (1,1/δ^2)) t :=
    H.comp_hasDerivAt (l := F.uncurry) (f := fun u => (u,u/δ^2+θ)) t ((hasDerivAt_id' t).prodMk
      (((hasDerivAt_id' t).div_const (δ^2)).add_const θ))
  have h₃ : HasDerivAt (fun u => F u (t/δ^2+θ)) (L (1,0)) t :=
    H.comp_hasDerivAt (l := F.uncurry) (f := fun u => (u,t/δ^2+θ)) t ((hasDerivAt_id' t).prodMk (hasDerivAt_const t (t/δ^2+θ)))
  rw [h₁.deriv,h₂.deriv,show shift (dt F) δ θ t = _ from h₃.deriv,← map_sub,
    ← smul_eq_mul,← map_smul]
  congr 1
  ext <;> simp [hd.ne']

theorem test_smooth (hf : ContDiff ℝ ∞ F.uncurry) (a b δ : ℝ) :
    ContDiff ℝ ∞ (test a b δ F) :=
  ContDiff.parametric_integral (μ := volume) (f := shift F δ) isCompact_Icc
    (Subset.refl _) isCompact_Icc.measure_lt_top.ne (shift_smooth hf δ)

theorem test_deriv (hf : ContDiff ℝ ∞ F.uncurry)
    (hs : ∀ θ, tsupport (fun t => F t θ) ⊆ Ioo a b)
    (hab : a ≤ b) (hd : 0 < δ) (θ : ℝ) :
    deriv (test a b δ F) θ = -(δ^2 * test a b δ (dt F) θ) := by
  have h₁ : ContDiff ℝ ∞ (shift F δ θ) :=
    (shift_smooth hf δ).comp (contDiff_const.prodMk contDiff_id)
  have h₂ : ContDiff ℝ ∞ (shift (dt F) δ θ) :=
    (shift_smooth (dt_smooth hf) δ).comp (contDiff_const.prodMk contDiff_id)
  have he : (∫ t in Icc a b, deriv (shift F δ θ) t) = 0 := by
    rw [integral_Icc_eq_integral_Ioo,← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hab,intervalIntegral.integral_deriv_eq_sub
        (fun t _ => h₁.differentiable (by simp) t)
        ((h₁.continuous_deriv (by simp)).intervalIntegrable _ _)]
    have hz (t) (ht : t ∉ Ioo a b) : shift F δ θ t = 0 :=
      image_eq_zero_of_notMem_tsupport (f := fun u => F u (t/δ^2+θ)) (fun h => ht (hs _ h))
    rw [hz a (by simp),hz b (by simp),sub_zero]
  change fderiv ℝ (fun u => ∫ t in Icc a b, shift F δ u t) θ 1 = _
  rw [Pressure.param_deriv_apply (f := shift F δ) isCompact_Icc (shift_smooth hf δ)]
  change (∫ t in Icc a b, deriv (fun u => shift F δ u t) θ) = _
  simp_rw [shift_deriv hf hd]
  rw [integral_const_mul,integral_sub
    ((h₁.continuous_deriv (by simp)).integrableOn_Icc) h₂.continuous.integrableOn_Icc,
    he,zero_sub,mul_neg]
  rfl

theorem test_bound (hf : ContDiff ℝ ∞ F.uncurry)
    (hs : ∀ θ, tsupport (fun t => F t θ) ⊆ Ioo a b)
    (ho : ∀ t θ, F t (θ+π) = - F t θ)
    (hab : a ≤ b) (hl : b-a ≤ 1) (hd : 0 < δ) (hB : 0 ≤ B)
    (k : ℕ) (hb : ∀ t ∈ Ioo a b, ∀ θ, |iteratedDeriv k (fun u => F u θ) t| ≤ B)
    (θ : ℝ) : |test a b δ F θ| ≤ (π/2)^k * δ^(2*k) * B := by
  induction k generalizing F θ with
  | zero =>
    rw [test,integral_Icc_eq_integral_Ioo,← Real.norm_eq_abs,pow_zero,mul_zero,pow_zero,
      mul_one,one_mul]
    refine (norm_setIntegral_le_of_norm_le_const (C := B) (lt_of_le_of_lt
      (measure_mono Ioo_subset_Icc_self) isCompact_Icc.measure_lt_top) ?_).trans ?_
    · intro t ht
      simpa only [shift,iteratedDeriv_zero,Real.norm_eq_abs] using hb t ht (t/δ^2+θ)
    rw [Real.volume_real_Ioo_of_le hab]
    exact mul_le_of_le_one_right hB hl
  | succ k ih =>
    have h₁ (u) : tsupport (fun t => dt F t u) ⊆ Ioo a b :=
      tsupport_deriv_subset.trans (hs u)
    have h₂ (t u) : dt F t (u+π) = -dt F t u := by
      unfold dt
      simp_rw [ho]
      have hd : ContDiff ℝ ∞ (fun x => F x u) := hf.comp (contDiff_id.prodMk contDiff_const)
      exact (hd.differentiable (by simp) t).hasDerivAt.neg.deriv
    have h₃ (t) (ht : t ∈ Ioo a b) (u) :
        |iteratedDeriv k (fun s => dt F s u) t| ≤ B := by
      simpa only [dt,iteratedDeriv_succ'] using hb t ht u
    let C := (π/2)^k * δ^(2*k) * B
    have h₄ (u) (_ : u ∈ univ) : ‖deriv (test a b δ F) u‖ ≤ δ^2*C := by
      rw [test_deriv hf hs hab hd,norm_neg,Real.norm_eq_abs,abs_mul,abs_of_nonneg (sq_nonneg _)]
      exact mul_le_mul_of_nonneg_left (ih (dt_smooth hf) h₁ h₂ h₃ u) (sq_nonneg _)
    have hh := (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
      (fun u _ => (test_smooth hf a b δ).differentiable (by simp) u)
      h₄ (mem_univ θ) (mem_univ (θ+π))
    have he : test a b δ F (θ+π) = -test a b δ F θ := by
      unfold test shift
      simp_rw [← add_assoc,ho]
      exact integral_neg _
    rw [he,show -test a b δ F θ - test a b δ F θ = (-2)*test a b δ F θ by ring,
      Real.norm_eq_abs,abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ) < 2),
      add_sub_cancel_left,Real.norm_of_nonneg Real.pi_pos.le] at hh
    unfold C at hh
    rw [pow_succ,Nat.mul_succ,pow_add]
    linarith only [hh]

end Odd

end NavierStokes.BoundaryDirection
