module

public import NavierStokes.BoundaryDirection.LinearMomentum
public import NavierStokes.Remainder.EllipticLoad
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Classical pressure in the unprojected variational equation. -/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ContDiff RealInnerProductSpace
noncomputable section

namespace NavierStokes.Linear.Boundary

open Domain Strong

variable {d : ℕ} {D : Domain d} {G : Background d} {a b t s h δ K R S M : ℝ}

open BoundaryDirection Pressure

variable {A : Background d} {p : ℝ → Point d → ℝ} {P : Point d → ℝ}

theorem pressure_path (D : Domain d) (hp : ContDiff ℝ ∞ p.uncurry) (a b : ℝ) :
    ∃ q : ℝ → D.Bulk ℝ, MemLp q 2 (timeMeasure a b) ∧ ∀ t, ⇑(q t) =ᵐ[D.bulk] p t := by
  have hc : Continuous (fun t => D.mulFamily hp t D.scalarOne) :=
    (D.mulFamily_smooth hp).continuous.clm_apply continuous_const
  refine ⟨_,(Energy.Galerkin.continuous_memLp_two hc.continuousOn).mono_measure
    (Measure.restrict_mono Ioo_subset_Icc_self le_rfl),?_⟩
  intro t
  filter_upwards [D.mulFamily_ae hp t D.scalarOne,D.scalarOne_ae] with x hx he
  rw [hx,he,mul_one]

variable [NeZero d]

theorem pressure_work {q : D.Bulk ℝ} {r : D.Velocity} (hp : ContDiff ℝ ∞ P)
    (hq : ⇑q =ᵐ[D.bulk] P) (hr : ⇑r =ᵐ[D.bulk] gradient P) (z : D.H10Graph) :
    ⟪q,D.traceDerivs z.val.snd⟫ + ⟪r,z.val.fst⟫ = 0 := by
  rw [D.traceDerivs_eq_sum,inner_sum,D.velocity_inner_components,← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro i _
  apply D.column_parts i i hp hq _ z
  filter_upwards [D.componentBulk_ae i r,hr] with x hx he
  rw [hx,he,← inner_gradient_left]
  exact (NormalWave.axes _ _).symm

theorem body_momentum_pressure (D : Domain d) (G A : Background d) (t : ℝ)
    {q : D.Bulk ℝ} {ρ : D.Velocity} (hp : ContDiff ℝ ∞ P)
    (hq : ⇑q =ᵐ[D.bulk] P)
    (hr : ⇑ρ =ᵐ[D.bulk] fun x => -counter G A (t,x) + gradient P x) :
    MomentumAt D G t (Remainder.bodyJet D A t).val (bodyRate D A t) q ρ := by
  have he : ⇑(ρ + counterLoad D G A t) =ᵐ[D.bulk] gradient P := by
    filter_upwards [Lp.coeFn_add ρ (counterLoad D G A t),hr,
      bodySlice_ae D (counter_smooth G A).continuous t] with x hx hy hz
    rw [hx,Pi.add_apply,hy,counterLoad,hz,add_right_comm,neg_add_cancel,zero_add]
  intro z
  have h₁ := pressure_work hp hq he z
  have h₂ := body_momentum D G A t z
  simp only [inner_zero_left,sub_zero,inner_sub_left,inner_neg_left,inner_add_left] at h₁ h₂ ⊢
  linarith only [h₁,h₂]

end NavierStokes.Linear.Boundary
