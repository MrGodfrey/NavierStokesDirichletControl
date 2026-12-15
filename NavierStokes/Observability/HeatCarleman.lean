module

public import NavierStokes.Observability.HeatSource
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Global scalar heat Carleman estimate with one interior observation

The endpoints are not assumed to vanish and no compatibility beyond
the homogeneous wall trace on the open interval is required. The signed
energy correction vanishes by the H¹ bound. All interval integrals of
the weighted squares are finite.
-/

@[expose] public section

open Set MeasureTheory Filter InnerProductSpace
open scoped ContDiff Topology RealInnerProductSpace

noncomputable section

namespace NavierStokes.Observability.Heat

variable {d : ℕ} {D : Domain d}

namespace SpatialBounds

variable {W : Set (Point d)} {F : D.SpatialWeight W} (B : SpatialBounds F)
    {l L s r R t K : ℝ} {u y : ℝ → Point d → ℝ}

theorem target_nonneg (hs : l^4+l^8 ≤ s) (ht : t ∈ Ioo 0 l)
    (u T : Point d → ℝ) (x : Point d) : 0 ≤ B.target u T L s l t x := by
  have hδ := B.δ_mem.1
  have hw : 0 < weight F.f L s l t x :=
    mul_pos (zero_lt_one.trans_le (one_le_q hs ht)) (Real.exp_pos _)
  dsimp only [target,scaledMass]
  positivity

/-- Full-interval heat Carleman estimate for a smooth Dirichlet field with
bounded spatial H¹ norm. The integrability of the positive target is also
part of the conclusion. -/
theorem carleman [NeZero d] (hW : MeasurableSet W) (hL : B.threshold ≤ L)
    (hl : 0 < l) (hs : l^4+l^8 ≤ s) (hy : Regular (Ioo 0 l) y)
    (hz : ∀ t ∈ Ioo 0 l, ∀ x ∈ frontier D.carrier, y t x = 0)
    (hK : ∀ t ∈ Ioo 0 l, (∫ x, ‖gradient (y t) x‖^2 + y t x ^ 2 ∂D.bulk) ≤ K)
    (hr : IntegrableOn (fun t => ∫ x, (dt y t x - lap (y t) x)^2 ∂D.bulk) (Ioc 0 l)) :
    let u := conjugate (phase F.f L s l) y
    let P := fun t => ∫ x, B.target (u t) (dt u t) L s l t x ∂D.bulk
    IntegrableOn P (Ioc 0 l) ∧
    (∫ t in Ioc 0 l, P t) ≤
      (∫ t in Ioc 0 l, source D F.f L s l y t) +
      2 * (B.m^2 * L^4) * ∫ t in Ioc 0 l, localMass D W F.f L s l y t := by
  have h₀ := B.threshold_large hL
  have hu := (phase_regular F.smooth L s l).conjugate hy
  obtain ⟨he₁,he₂⟩ := B.endpoint_zero hL hs hy hl hK
  have hi := source_integrable F h₀ hl hs hy hr
  have hj := localMass_integrable F h₀ hl hs hy hK
  have hj' : ∀ᵐ t ∂volume.restrict (Ioc 0 l), 0 ≤ localMass D W F.f L s l y t := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht using localMass_nonneg F h₀ hs y ht
  refine open_estimate hl he₁ he₂
    (fun t ht => integral_nonneg (B.target_nonneg hs ht _ _)) ?_
  intro r R hR hI
  refine ⟨(B.target_regular hu L s).integrable_mass D hI,?_⟩
  have hsub : Ioc r R ⊆ Ioc 0 l := (Ioc_subset_Icc_self.trans hI).trans Ioo_subset_Ioc_self
  have hsub' : Ioc r R ≤ᵐ[volume] Ioc 0 l := ae_of_all _ fun _ h => hsub h
  exact (B.carleman_interval hW hL hs hy hz hR hI).trans (add_le_add
    (setIntegral_mono_set hi (ae_of_all _ (source_nonneg D F.f L s l y)) hsub')
    (mul_le_mul_of_nonneg_left (setIntegral_mono_set hj hj' hsub') (by positivity)))

end SpatialBounds

end NavierStokes.Observability.Heat
