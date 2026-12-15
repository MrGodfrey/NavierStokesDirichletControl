module

public import NavierStokes.Observability.InteriorDrift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The local pressure identity at a fixed time

The time derivatives T of the velocity and Z of the pressure test
enter as independent slots. Their two pairings form the exact product
derivative. The other terms are pairings with undifferentiated velocity.
-/

@[expose] public section

open Set MeasureTheory Filter InnerProductSpace
open scoped ContDiff Topology RealInnerProductSpace

noncomputable section

namespace NavierStokes.Observability.Heat

variable {d : ℕ} {D : Domain d}

variable {O : Domain d} {B u z T Z : Components d} {p χ : Point d → ℝ}

/-- Shifted momentum equation at a single time. -/
def PressureBalance (D : Domain d) (B u T : Components d) (p : Point d → ℝ) :=
  ∀ x ∈ D.carrier, ∀ i, T i x + (dir i p x - lap (u i) x) = drift B u i x

/-- Compact test field used to localize the pressure gradient. -/
def pTest (χ p : Point d → ℝ) : Components d := fun i x => χ x * dir i p x

/-- Source in the local identity, paired against the velocity. -/
def localLoad (B z Z : Components d) : Components d :=
  fun i x => lap (z i) x - transfer B z i x + Z i x

theorem localLoad_smooth (hB : ∀ i, ContDiff ℝ ∞ (B i))
    (hz : ∀ i, ContDiff ℝ ∞ (z i)) (hZ : ∀ i, ContDiff ℝ ∞ (Z i)) (i : Fin d) :
    ContDiff ℝ ∞ (localLoad B z Z i) :=
  ((lap_smooth (hz i)).sub (transfer_smooth hB hz i)).add (hZ i)

theorem pTest_smooth (hχ : ContDiff ℝ ∞ χ) (hp : ContDiff ℝ ∞ p) (i : Fin d) :
    ContDiff ℝ ∞ (pTest χ p i) :=
  hχ.mul (dir_smooth hp i)

theorem pTest_support (χ p : Point d → ℝ) (i : Fin d) :
    tsupport (pTest χ p i) ⊆ tsupport χ :=
  tsupport_mul_subset_left

private theorem balance_pair [NeZero d] (hB : ∀ i, ContDiff ℝ ∞ (B i))
    (hu : ∀ i, ContDiff ℝ ∞ (u i)) (hT : ∀ i, ContDiff ℝ ∞ (T i))
    (hp : ContDiff ℝ ∞ p) (hz : ∀ i, ContDiff ℝ ∞ (z i))
    (hs : ∀ i, tsupport (z i) ⊆ D.carrier) (h : PressureBalance D B u T p) (i : Fin d) :
    pair D (z i) (dir i p) + pair D (T i) (z i) =
      pair D (z i) (drift B u i) + pair D (u i) (lap (z i)) := by
  rw [pair_comm D (T i),← pair_lap (hz i) (hu i) (hs i),
    ← pair_add D (hz i) (dir_smooth hp i) (hT i),
    ← pair_add D (hz i) (drift_smooth hB hu i) (lap_smooth (hu i))]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem D.isOpen.measurableSet] with x hx
  exact congrArg (fun a => z i x * a) (by linarith only [h x hx i])

theorem local_identity [NeZero d] (hB : ∀ i, ContDiff ℝ ∞ (B i))
    (hu : ∀ i, ContDiff ℝ ∞ (u i)) (hT : ∀ i, ContDiff ℝ ∞ (T i))
    (hp : ContDiff ℝ ∞ p) (hz : ∀ i, ContDiff ℝ ∞ (z i)) (hZ : ∀ i, ContDiff ℝ ∞ (Z i))
    (hs : ∀ i, tsupport (z i) ⊆ D.carrier) (h : PressureBalance D B u T p) :
    vecPair D z (fun i => dir i p) + (vecPair D T z + vecPair D u Z) =
      vecPair D u (localLoad B z Z) := by
  have he := drift_transfer hB hu hz hs
  have hi := Finset.sum_congr (s₁ := Finset.univ) rfl
    (fun i _ => balance_pair hB hu hT hp hz hs h i)
  have hj (i : Fin d) : pair D (u i) (localLoad B z Z i) =
      pair D (u i) (lap (z i)) - pair D (u i) (transfer B z i) + pair D (u i) (Z i) := by
    unfold localLoad
    rw [pair_add D (hu i) ((lap_smooth (hz i)).sub (transfer_smooth hB hz i)) (hZ i),
      pair_sub D (hu i) (lap_smooth (hz i)) (transfer_smooth hB hz i)]
  simp only [vecPair,hj,Finset.sum_add_distrib,Finset.sum_sub_distrib] at he hi ⊢
  linarith only [he,hi]

theorem pTest_identity (D : Domain d) (hχ : ContDiff ℝ ∞ χ) (hp : ContDiff ℝ ∞ p) :
    vecPair D (pTest χ p) (fun i => dir i p) =
      ∫ x, χ x * ‖gradient p x‖^2 ∂D.bulk := by
  have hi (i : Fin d) : Integrable (fun x => pTest χ p i x * dir i p x) D.bulk :=
    integrable_bulk D ((pTest_smooth hχ hp i).mul (dir_smooth hp i)).continuous
  unfold vecPair pair
  rw [← integral_finsetSum _ (fun i _ => hi i)]
  apply integral_congr_ae
  refine ae_of_all _ (fun x => ?_)
  dsimp only
  rw [← grad_sum_sq,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [pTest,sq,mul_assoc]

theorem local_criterion [NeZero d] (ho : O.carrier ⊆ D.carrier)
    (hχ : ContDiff ℝ ∞ χ) (hn : ∀ x, 0 ≤ χ x)
    (hc : ∀ x ∈ O.carrier, χ x = 1) (hs : tsupport χ ⊆ D.carrier)
    (hB : ∀ i, ContDiff ℝ ∞ (B i)) (hu : ∀ i, ContDiff ℝ ∞ (u i))
    (hT : ∀ i, ContDiff ℝ ∞ (T i)) (hp : ContDiff ℝ ∞ p)
    (hZ : ∀ i, ContDiff ℝ ∞ (Z i)) (h : PressureBalance D B u T p) :
    (∫ x, ‖gradient p x‖^2 ∂O.bulk) +
      (vecPair D T (pTest χ p) + vecPair D u Z) ≤ vecPair D u (localLoad B (pTest χ p) Z) := by
  rw [← local_identity hB hu hT hp (pTest_smooth hχ hp) hZ
    (fun i => (pTest_support χ p i).trans hs) h,pTest_identity D hχ hp]
  refine add_le_add_left ?_ _
  rw [← subdomain_measure ho,← integral_indicator O.isOpen.measurableSet]
  have hi : Integrable (fun x => ‖gradient p x‖^2) D.bulk :=
    integrable_bulk D ((grad_smooth hp).continuous.norm.pow 2)
  have hj : Integrable (fun x => χ x * ‖gradient p x‖^2) D.bulk :=
    integrable_bulk D (hχ.continuous.mul ((grad_smooth hp).continuous.norm.pow 2))
  apply integral_mono (hi.indicator O.isOpen.measurableSet) hj
  intro x
  dsimp only
  by_cases hx : x ∈ O.carrier
  · rw [indicator_of_mem hx,hc x hx,one_mul]
  rw [indicator_of_notMem hx]
  exact mul_nonneg (hn x) (sq_nonneg _)

end NavierStokes.Observability.Heat
