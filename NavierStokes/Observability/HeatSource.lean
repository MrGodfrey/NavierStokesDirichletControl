module

public import NavierStokes.Observability.HeatDecay
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Integrability of the source and local observation weights

No global boundedness of the pointwise solution is required. It suffices
to have bounded spatial mass and a square-integrable heat residual.
-/

@[expose] public section

open Set MeasureTheory Filter InnerProductSpace
open scoped ContDiff Topology RealInnerProductSpace

noncomputable section

namespace NavierStokes.Observability.Heat

variable {d : ℕ} {D : Domain d}

variable {W : Set (Point d)} {F : D.SpatialWeight W} {l L s r R K : ℝ}
    {u y : ℝ → Point d → ℝ}

theorem Regular.restricted_mass (D : Domain d) (W : Set (Point d))
    (hu : Regular (Ioo 0 l) u) (hI : Icc r R ⊆ Ioo 0 l) :
    IntegrableOn (fun t => ∫ x in W, u t x ∂D.bulk) (Ioc r R) := by
  have hm : Integrable (Function.uncurry u)
      ((volume.restrict (Ioc r R)).prod (D.bulk.restrict W)) := by
    apply (hu.integrable D hI).mono_measure
    exact Measure.prod_mono le_rfl Measure.restrict_le_self
  exact hm.integral_prod_left

private theorem integrate_majorant {f g : ℝ → ℝ} (hl : 0 < l)
    (hf : ∀ a b, Icc a b ⊆ Ioo 0 l → IntegrableOn f (Ioc a b))
    (hg : IntegrableOn g (Ioc 0 l)) (hi : ∀ t ∈ Ioo 0 l, f t ∈ Icc 0 (g t)) :
    IntegrableOn f (Ioc 0 l) := by
  have he : ∀ᵐ t ∂volume.restrict (Ioc 0 l), 0 ≤ g t := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht using
      (hi t ht).1.trans (hi t ht).2
  refine (open_estimate (E := fun _ => 0) hl tendsto_const_nhds tendsto_const_nhds
    (fun t ht => (hi t ht).1) (C := ∫ t in Ioc 0 l, g t) ?_).1
  intro a b _ hI
  have hs := (Ioc_subset_Icc_self.trans hI).trans Ioo_subset_Ioc_self
  refine ⟨hf a b hI,?_⟩
  rw [sub_zero,add_zero]
  refine le_trans ?_ (setIntegral_mono_set hg he (ae_of_all _ fun _ ht => hs ht))
  exact setIntegral_mono_on (hf a b hI) (hg.mono_set hs) measurableSet_Ioc
    fun t ht => (hi t (hI (Ioc_subset_Icc_self ht))).2

/-- Observation of the original scalar field. -/
def localMass (D : Domain d) (W : Set (Point d)) (η : Point d → ℝ) (L s l : ℝ)
    (y : ℝ → Point d → ℝ) (t : ℝ) :=
  ∫ x in W, massWeight L (q s l t) (η x) * y t x ^ 2 ∂D.bulk

/-- Weighted heat residual of the original scalar field. -/
def source (D : Domain d) (η : Point d → ℝ) (L s l : ℝ)
    (y : ℝ → Point d → ℝ) (t : ℝ) :=
  ∫ x, Real.exp (-2 * phase η L s l t x) * (dt y t x - lap (y t) x)^2 ∂D.bulk

theorem localMass_nonneg (F : D.SpatialWeight W)
    (hL : 8 ≤ L) (hs : l^4+l^8 ≤ s) (y : ℝ → Point d → ℝ)
    {t : ℝ} (ht : t ∈ Ioo 0 l) : 0 ≤ localMass D W F.f L s l y t := by
  apply integral_nonneg_of_ae
  have hq := zero_le_one.trans (one_le_q hs ht)
  filter_upwards [ae_restrict_of_ae (ae_restrict_mem D.isOpen.measurableSet)] with x hx
  exact mul_nonneg (mass_bounds hL hq ⟨(F.pos _ hx).le,F.upper _ (subset_closure hx)⟩).1
    (sq_nonneg _)

theorem localMass_integrable (F : D.SpatialWeight W) (hL : 8 ≤ L)
    (hl : 0 < l) (hs : l^4+l^8 ≤ s) (hy : Regular (Ioo 0 l) y)
    (hK : ∀ t ∈ Ioo 0 l, (∫ x, ‖gradient (y t) x‖^2 + y t x ^ 2 ∂D.bulk) ≤ K) :
    IntegrableOn (localMass D W F.f L s l y) (Ioc 0 l) := by
  let U t x := massWeight L (q s l t) (F.f x) * y t x ^ 2
  have hU : Regular (Ioo 0 l) U :=
    ((((Regular.const isOpen_Ioo (-2)).mul (phase_regular F.smooth L s l)).exp).mul
      ((weight_regular F.smooth L s l).pow 3)).mul (hy.pow 2)
  refine integrate_majorant (g := fun _ => bound L 3 * K) hl
    (fun _ _ hI => hU.restricted_mass D W hI) (integrableOn_const measure_Ioc_lt_top.ne) ?_
  intro t ht
  have hq := zero_le_one.trans (one_le_q hs ht)
  have hb : 0 ≤ bound L 3 := by unfold bound; positivity
  let P := fun x => ‖gradient (y t) x‖^2 + y t x ^ 2
  have hP : Integrable P D.bulk := integrable_bulk D
    ((((grad_smooth (hy.slice ht)).continuous.norm).pow 2).add ((hy.slice ht).continuous.pow 2))
  refine ⟨localMass_nonneg F hL hs y ht,?_⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hK t ht) hb)
  rw [← integral_const_mul]
  have hn : ∀ᵐ x ∂D.bulk, 0 ≤ bound L 3 * P x :=
    ae_of_all _ fun _ => mul_nonneg hb (add_nonneg (sq_nonneg _) (sq_nonneg _))
  refine le_trans ?_ (setIntegral_le_integral (s := W) (hP.const_mul _) hn)
  have hi : Integrable (U t) D.bulk := integrable_bulk D (hU.slice ht).continuous
  apply integral_mono_ae hi.restrict (hP.const_mul _).restrict
  filter_upwards [ae_restrict_of_ae (ae_restrict_mem D.isOpen.measurableSet)] with x hx
  have hm := mass_bounds hL hq (show F.f x ∈ Icc 0 1 from
    ⟨(F.pos x hx).le,F.upper x (subset_closure hx)⟩)
  exact mul_le_mul hm.2 (le_add_of_nonneg_left (sq_nonneg _)) (sq_nonneg _) hb

theorem source_nonneg (D : Domain d) (η : Point d → ℝ) (L s l : ℝ)
    (y : ℝ → Point d → ℝ) (t : ℝ) : 0 ≤ source D η L s l y t :=
  integral_nonneg fun _ => mul_nonneg (Real.exp_pos _).le (sq_nonneg _)

theorem source_integrable (F : D.SpatialWeight W) (hL : 8 ≤ L)
    (hl : 0 < l) (hs : l^4+l^8 ≤ s) (hy : Regular (Ioo 0 l) y)
    (hr : IntegrableOn (fun t => ∫ x, (dt y t x - lap (y t) x)^2 ∂D.bulk) (Ioc 0 l)) :
    IntegrableOn (source D F.f L s l y) (Ioc 0 l) := by
  let U t x := (dt y t x - lap (y t) x)^2
  have hU : Regular (Ioo 0 l) U := (hy.time_smooth.sub hy.laplacian).pow 2
  have hG := (((Regular.const isOpen_Ioo (-2)).mul (phase_regular F.smooth L s l)).exp).mul hU
  refine integrate_majorant hl (fun _ _ hI => hG.integrable_mass D hI) hr ?_
  intro t ht
  refine ⟨source_nonneg ..,?_⟩
  apply integral_mono_ae (integrable_bulk D (hG.slice ht).continuous)
    (integrable_bulk D (hU.slice ht).continuous)
  filter_upwards [ae_restrict_mem D.isOpen.measurableSet] with x hx
  have hq := zero_le_one.trans (one_le_q hs ht)
  have hp : 0 ≤ phase F.f L s l t x := hq.trans (A_bounds hL hq
    ⟨(F.pos x hx).le,F.upper x (subset_closure hx)⟩).1
  exact mul_le_of_le_one_left (sq_nonneg _) (Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (by norm_num) hp))

end NavierStokes.Observability.Heat
