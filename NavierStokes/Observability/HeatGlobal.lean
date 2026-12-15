module

public import NavierStokes.Observability.HeatCompare
import Mathlib.Tactic.Positivity

/-!
# Carleman estimate for the original heat variables

The estimate includes the weighted time derivative, Laplacian, gradient
and value. The right hand side uses only the weighted residual in the
domain and the weighted value in the observation region.
-/

@[expose] public section

open Set MeasureTheory Filter InnerProductSpace
open scoped ContDiff Topology RealInnerProductSpace

noncomputable section

namespace NavierStokes.Observability.Heat

variable {d : ℕ} {D : Domain d}

variable {l L s t K : ℝ} {u y : ℝ → Point d → ℝ}

theorem Regular.div {I : Set ℝ} (hu : Regular I u) (hy : Regular I y)
    (h : ∀ t ∈ I, ∀ x, y t x ≠ 0) : Regular I (fun t x => u t x / y t x) :=
  ⟨hu.isOpen,fun t ht x => (hu.smooth t ht x).div (hy.smooth t ht x) (h t ht x)⟩

theorem original_regular {η : Point d → ℝ} (hη : ContDiff ℝ ∞ η)
    (L : ℝ) (hs : l^4+l^8 ≤ s) (hy : Regular (Ioo 0 l) y) :
    Regular (Ioo 0 l) (original η L s l y) := by
  have ha := phase_regular hη L s l
  have hx := weight_regular hη L s l
  have hw : ∀ t ∈ Ioo 0 l, ∀ x, weight η L s l t x ≠ 0 := fun _ ht _ =>
    (mul_pos (zero_lt_one.trans_le (one_le_q hs ht)) (Real.exp_pos _)).ne'
  have hg : Regular (Ioo 0 l) (fun t x => ‖gradient (y t) x‖^2) := by
    simpa only [funext (dot_self _)] using hy.dot hy
  exact ((Regular.const isOpen_Ioo (-2) |>.mul ha).exp).mul
    (((((hy.time_smooth.pow 2).add (hy.laplacian.pow 2)).div hx hw).add
      (((Regular.const isOpen_Ioo (L^2)).mul hx).mul hg)).add
      (((Regular.const isOpen_Ioo (L^4)).mul (hx.pow 3)).mul (hy.pow 2)))

theorem original_nonneg (η : Point d → ℝ) (L : ℝ) (hs : l^4+l^8 ≤ s)
    (y : ℝ → Point d → ℝ) (ht : t ∈ Ioo 0 l) (x : Point d) :
    0 ≤ original η L s l y t x := by
  have hw : 0 < weight η L s l t x :=
    mul_pos (zero_lt_one.trans_le (one_le_q hs ht)) (Real.exp_pos _)
  dsimp only [original,density]
  positivity

namespace SpatialBounds

variable {W : Set (Point d)} {F : D.SpatialWeight W} (B : SpatialBounds F)

/-- Scalar global heat estimate in the original variables. -/
theorem original_estimate [NeZero d] (hW : MeasurableSet W) (hL : B.threshold ≤ L)
    (hl : 0 < l) (hs : l^4+l^8 ≤ s) (hy : Regular (Ioo 0 l) y)
    (hz : ∀ t ∈ Ioo 0 l, ∀ x ∈ frontier D.carrier, y t x = 0)
    (hK : ∀ t ∈ Ioo 0 l, (∫ x, ‖gradient (y t) x‖^2 + y t x ^ 2 ∂D.bulk) ≤ K)
    (hr : IntegrableOn (fun t => ∫ x, (dt y t x - lap (y t) x)^2 ∂D.bulk) (Ioc 0 l)) :
    let P := fun t => ∫ x, original F.f L s l y t x ∂D.bulk
    IntegrableOn P (Ioc 0 l) ∧
    (∫ t in Ioc 0 l, P t) ≤ B.comparison * (
      (∫ t in Ioc 0 l, source D F.f L s l y t) +
      2 * (B.m^2 * L^4) * ∫ t in Ioc 0 l, localMass D W F.f L s l y t) := by
  let u := conjugate (phase F.f L s l) y
  let Q := fun t => ∫ x, B.target (u t) (dt u t) L s l t x ∂D.bulk
  have hu := (phase_regular F.smooth L s l).conjugate hy
  have hf := original_regular F.smooth L hs hy
  have hg := B.target_regular hu L s
  obtain ⟨hi,hc⟩ := B.carleman hW hL hl hs hy hz hK hr
  have hn : ∀ᵐ t ∂volume.restrict (Ioc 0 l), 0 ≤ Q t := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact integral_nonneg (B.target_nonneg hs ht _ _)
  refine open_estimate (E := fun _ => 0) hl tendsto_const_nhds tendsto_const_nhds
    (fun t ht => integral_nonneg (original_nonneg F.f L hs y ht)) ?_
  intro a b _ hI
  have hsub := (Ioc_subset_Icc_self.trans hI).trans Ioo_subset_Ioc_self
  have he := (setIntegral_mono_set hi hn (ae_of_all _ fun _ ht => hsub ht)).trans hc
  refine ⟨hf.integrable_mass D hI,?_⟩
  rw [sub_zero,add_zero]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he B.comparison_pos.le)
  rw [← integral_const_mul]
  refine setIntegral_mono_on (hf.integrable_mass D hI)
    ((hi.mono_set hsub).const_mul _) measurableSet_Ioc ?_
  intro t ht
  have ht' := hI (Ioc_subset_Icc_self ht)
  have hj := integrable_bulk D (hg.slice ht').continuous
  rw [← integral_const_mul]
  apply integral_mono_ae (integrable_bulk D (hf.slice ht').continuous) (hj.const_mul _)
  filter_upwards [ae_restrict_mem D.isOpen.measurableSet] with x hx
  exact B.original_le hL hs hy ht' (subset_closure hx)

end SpatialBounds

end NavierStokes.Observability.Heat
