module

public import NavierStokes.Observability.PressureIdentity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-!
# A localized Cauchy inequality for the pressure test

The dual tests vanish outside the observation set. Consequently only
the local L² velocity appears in the Cauchy estimate, while the dual
norm can be estimated on the whole domain.
-/

@[expose] public section

open Set MeasureTheory Filter InnerProductSpace
open scoped ContDiff Topology RealInnerProductSpace

noncomputable section

namespace NavierStokes.Observability.Heat

variable {d : ℕ} {D : Domain d}

variable {W : Set (Point d)} {f g : Point d → ℝ} {B u z Z : Components d}

theorem localLoad_vanish (B : Components d) (hz : ∀ i, ContDiff ℝ ∞ (z i))
    (hs : ∀ i, tsupport (z i) ⊆ W) (hs' : ∀ i, tsupport (Z i) ⊆ W)
    (i : Fin d) (x : Point d) (hx : x ∉ W) : localLoad B z Z i x = 0 := by
  have hi (j) := image_eq_zero_of_notMem_tsupport (f := z j) (mt (@hs j x) hx)
  have hj := image_eq_zero_of_notMem_tsupport (f := Z i) (mt (@hs' i x) hx)
  have hk (j) : dir j (dir j (z i)) x = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => hx
      (hs i (dir_support _ j (dir_support _ j h))))
  have hm (j) : dir j (fun y => B j y * z i y) x = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    exact fun h => hx (hs i (tsupport_mul_subset_right (dir_support _ j h)))
  simp only [localLoad,transfer,lap_sum (hz i),hk,hm,hi,hj,mul_zero,add_zero,
    Finset.sum_const_zero,sub_zero]

private theorem scalar_cs {μ : Measure (Point d)} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    (∫ x, f x * g x ∂μ)^2 ≤ (∫ x, f x ^ 2 ∂μ) * (∫ x, g x ^ 2 ∂μ) := by
  have hn {w : Point d → ℝ} (hw : MemLp w 2 μ) :
      ‖hw.toLp w‖^2 = ∫ x, w x ^ 2 ∂μ := by
    rw [Domain.l2_norm_sq]
    apply integral_congr_ae
    filter_upwards [hw.coeFn_toLp] with x hx
    rw [hx,Real.norm_eq_abs,sq_abs]
  have he : (∫ x, f x * g x ∂μ) = ⟪hf.toLp f,hg.toLp g⟫ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hf.coeFn_toLp,hg.coeFn_toLp] with x hx hy
    rw [hx,hy,Real.inner_apply,mul_comm]
  rw [he,← hn hf,← hn hg,← mul_pow,← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2

theorem pair_local (D : Domain d) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hs : ∀ x ∉ W, g x = 0) :
    pair D f g ^ 2 ≤ (∫ x in W, f x ^ 2 ∂D.bulk) * (∫ x, g x ^ 2 ∂D.bulk) := by
  have he := setIntegral_eq_integral_of_forall_compl_eq_zero (μ := D.bulk)
    (s := W) (f := fun x => f x * g x) (fun x hx => by simp [hs x hx])
  rw [pair,← he]
  have hm : D.bulk.restrict W ≤ D.bulk := Measure.restrict_le_self
  refine (scalar_cs ((D.continuous_mem_bulk hf.continuous).mono_measure hm)
    ((D.continuous_mem_bulk hg.continuous).mono_measure hm)).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (integral_nonneg fun _ => sq_nonneg _)
  exact integral_mono_measure hm (ae_of_all _ fun _ => sq_nonneg _)
    (integrable_bulk D (hg.continuous.pow 2))

/-- Unweighted velocity observation in component notation. -/
def velocityObservation (D : Domain d) (W : Set (Point d)) (u : Components d) :=
  ∫ x in W, ∑ i, (u i x)^2 ∂D.bulk

theorem velocityObservation_nonneg (D : Domain d) (W : Set (Point d)) (u : Components d) :
    0 ≤ velocityObservation D W u :=
  integral_nonneg fun _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _)

theorem vecPair_local (hu : ∀ i, ContDiff ℝ ∞ (u i)) (hz : ∀ i, ContDiff ℝ ∞ (z i))
    (hs : ∀ i, ∀ x ∉ W, z i x = 0) {C : ℝ}
    (hc : ∀ i, (∫ x, z i x ^ 2 ∂D.bulk) ≤ C) :
    vecPair D u z ^ 2 ≤ (d:ℝ) * velocityObservation D W u * C := by
  have he : vecPair D u z ^ 2 ≤ (d:ℝ) * ∑ i, pair D (u i) (z i)^2 := by
    simpa [vecPair] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun _ : Fin d => (1:ℝ)) (fun i => pair D (u i) (z i))
  have hi (i) : Integrable (fun x => u i x ^ 2) (D.bulk.restrict W) :=
    (integrable_bulk D ((hu i).continuous.pow 2)).integrableOn
  rw [velocityObservation,integral_finsetSum _ (fun i _ => hi i),mul_assoc,Finset.sum_mul]
  refine he.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_)
    (Nat.cast_nonneg _))
  exact (pair_local D (hu i) (hz i) (hs i)).trans
    (mul_le_mul_of_nonneg_left (hc i) (integral_nonneg fun _ => sq_nonneg _))

end NavierStokes.Observability.Heat
