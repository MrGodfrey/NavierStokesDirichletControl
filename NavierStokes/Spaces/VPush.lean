module

public import NavierStokes.Spaces.VInput

/-!
# Spatial derivatives of the smoothed pushforward

The exact derivative formula holds on the entire output space. Its proof uses
zero Dirichlet data through integration by parts in the input variable.
-/

@[expose] public section

open Set MeasureTheory Filter Metric
open scoped ContDiff RealInnerProductSpace Pointwise Topology

noncomputable section

namespace NavierStokes.Domain

variable {d : ℕ} {D : Domain d}

private theorem smul_matrix_integrable {A : Point d → SpatialEnd d} {k : Point d → ℝ}
    (hk : Continuous k) (ha : Continuous A) (u : D.Velocity) :
    Integrable (fun x => k x • A x (u x)) D.bulk :=
  D.matrix_integrable (hk.smul ha) u

variable (D) (u : D.Velocity) {Φ : Point d → Point d} {ρ : Point d → ℝ}

theorem smoothPush_fderiv_vector (hΦ : ContDiff ℝ ∞ Φ) (hρ : ContDiff ℝ ∞ ρ)
    (y e : Point d) : fderiv ℝ (D.smoothPush u Φ ρ) y e =
      ∫ x, fderiv ℝ (fun z => ρ (z - Φ x)) y e • fderiv ℝ Φ x (u x) ∂D.bulk := by
  have hkernel : ContDiff ℝ ∞ (Function.uncurry fun z x => ρ (z - Φ x)) :=
    hρ.comp (contDiff_fst.sub (hΦ.comp contDiff_snd))
  have hd : Continuous (fun x => fderiv ℝ (fun z => ρ (z - Φ x)) y e) :=
    ((Pressure.param_deriv_smooth hkernel).continuous.comp
      (continuous_const.prodMk continuous_id)).clm_apply continuous_const
  have hi := smul_matrix_integrable hd (hΦ.continuous_fderiv (by simp)) u
  apply PiLp.ext
  intro i
  let L : Point d →L[ℝ] ℝ := EuclideanSpace.proj i
  have he : fderiv ℝ (fun z => D.smoothPush u Φ ρ z i) y e =
      L (fderiv ℝ (D.smoothPush u Φ ρ) y e) := by
    change fderiv ℝ (L ∘ D.smoothPush u Φ ρ) y e = _
    rw [fderiv_comp _ L.differentiableAt
      ((D.smoothPush_contDiff u hΦ hρ).differentiable (by simp) y), L.fderiv]
    rfl
  change L _ = L _
  rw [← he,D.smoothPush_fderiv u hΦ hρ,← L.integral_comp_comm hi]
  apply integral_congr_ae
  filter_upwards with x
  rw [map_smul,smul_eq_mul,mul_comm]
  rfl

namespace InwardFlow

variable {D} (F : D.InwardFlow) {z : D.Jet (Point d)} {δ : ℝ}

theorem derivative_formula (hz : z ∈ closure (D.compactJets (Point d))) (hr : F.regular δ)
    (hρ : ContDiff ℝ ∞ ρ) (j : Fin d) (y : Point d) :
    fderiv ℝ (D.smoothPush z.fst (F.phi δ) ρ) y (axis j) =
      D.schurPush (F.derivativeInput z j hr) (F.phi δ) ρ y := by
  let k := fun x => ρ (y - F.phi δ x)
  have hk : ContDiff ℝ ∞ k := hρ.comp (contDiff_const.sub (F.phi_smooth δ))
  let L := fun i x => fderiv ℝ k x (axis i) • F.coeff j i δ x (z.fst x)
  let R := fun i x => k x • (F.coeff j i δ x (z.snd i x) + F.coeffDeriv j i δ x (z.fst x))
  have hL (i : Fin d) (_ : i ∈ Finset.univ) : Integrable (L i) D.bulk :=
    smul_matrix_integrable ((hk.continuous_fderiv (by simp)).clm_apply continuous_const)
      (F.coeff_smooth j i hr).continuous _
  have hR (i : Fin d) (_ : i ∈ Finset.univ) : Integrable (R i) D.bulk := by
    simp only [R,smul_add]
    exact (smul_matrix_integrable hk.continuous (F.coeff_smooth j i hr).continuous
      (z.snd i)).add (smul_matrix_integrable hk.continuous
        (F.coeffDeriv_continuous j i hr) z.fst)
  have he (i : Fin d) : (∫ x, L i x ∂D.bulk) = -∫ x, R i x ∂D.bulk :=
    zeroTrace_matrix_kernel hz (F.coeff_smooth j i hr) hk i
  have hsum : (∫ x, ∑ i, L i x ∂D.bulk) = -∫ x, ∑ i, R i x ∂D.bulk := by
    rw [integral_finsetSum _ hL,integral_finsetSum _ hR]
    simp only [he,Finset.sum_neg_distrib]
  have hl (x : Point d) : (∑ i, L i x) =
      -(fderiv ℝ (fun w => ρ (w - F.phi δ x)) y (axis j) •
        fderiv ℝ (F.phi δ) x (z.fst x)) :=
    F.coeff_contract j hr hρ x y _
  simp only [hl,integral_neg,neg_inj] at hsum
  rw [D.smoothPush_fderiv_vector _ (F.phi_smooth δ) hρ, hsum]
  apply integral_congr_ae
  filter_upwards [F.derivativeInput_ae z j hr] with x hx
  rw [hx,Finset.smul_sum]

end InwardFlow

end NavierStokes.Domain
