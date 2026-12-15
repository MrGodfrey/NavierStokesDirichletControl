module

public import NavierStokes.Observability.JetFamily
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Interior scalar pairings and spatial integration by parts

Compact support of one factor removes the boundary terms. Both the
first-order skew identity and the second-order symmetric identity
are stated on the physical domain.
-/

@[expose] public section

open Set MeasureTheory Filter InnerProductSpace
open scoped ContDiff Topology RealInnerProductSpace

noncomputable section

namespace NavierStokes.Observability.Heat

variable {d : ℕ} {D : Domain d}

variable {f g h : Point d → ℝ} {α : Type*}

/-- Scalar bulk pairing of two representatives. -/
def pair (D : Domain d) (f g : Point d → ℝ) := ∫ x, f x * g x ∂D.bulk

theorem pair_comm (D : Domain d) (f g : Point d → ℝ) :
    pair D f g = pair D g f := by simp only [pair,mul_comm]

theorem pair_add (D : Domain d) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hh : ContDiff ℝ ∞ h) : pair D f (fun x => g x + h x) = pair D f g + pair D f h := by
  simp only [pair,mul_add]
  exact integral_add (integrable_bulk D (hf.mul hg).continuous)
    (integrable_bulk D (hf.mul hh).continuous)

theorem pair_sub (D : Domain d) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hh : ContDiff ℝ ∞ h) : pair D f (fun x => g x - h x) = pair D f g - pair D f h := by
  simp only [pair,mul_sub]
  exact integral_sub (integrable_bulk D (hf.mul hg).continuous)
    (integrable_bulk D (hf.mul hh).continuous)

theorem pair_sum (D : Domain d) (s : Finset α) (hf : ContDiff ℝ ∞ f)
    {g : α → Point d → ℝ} (hg : ∀ i, ContDiff ℝ ∞ (g i)) :
    pair D f (fun x => ∑ i ∈ s, g i x) = ∑ i ∈ s, pair D f (g i) := by
  simp only [pair,Finset.mul_sum]
  exact integral_finsetSum _ (fun i _ => integrable_bulk D (hf.mul (hg i)).continuous)

theorem pair_mul (D : Domain d) (f g h : Point d → ℝ) :
    pair D f (fun x => g x * h x) = pair D h (fun x => g x * f x) := by
  apply integral_congr_ae
  exact ae_of_all _ (fun x => by dsimp only; ring)

theorem pair_dir [NeZero d] (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hs : tsupport f ⊆ D.carrier) (i : Fin d) :
    pair D f (dir i g) = -pair D g (dir i f) := by
  have he := Domain.Gauss.integral_direction D (hf.mul hg) (axis i)
  have hw : (∫ x, f x * g x * ⟪D.normal x,axis i⟫ ∂D.surface) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [D.ae_boundary] with x hx
    rw [D.isOpen.frontier_eq] at hx
    have hz := image_eq_zero_of_notMem_tsupport (f := f) (mt (@hs x) hx.2)
    simp only [hz,zero_mul,Pi.zero_apply]
  rw [hw,eq_comm] at he
  have hz := (mul_eq_zero.mp he).resolve_left (NNReal.coe_ne_zero.mpr (Area.surfaceScale_pos d).ne')
  change (∫ x, dir i (fun y => f y * g y) x ∂D.bulk) = 0 at hz
  simp_rw [dir_mul hf hg] at hz
  have hi : Integrable (fun x => f x * dir i g x) D.bulk :=
    integrable_bulk D (hf.mul (dir_smooth hg i)).continuous
  have hj : Integrable (fun x => g x * dir i f x) D.bulk :=
    integrable_bulk D (hg.mul (dir_smooth hf i)).continuous
  rw [integral_add hi hj] at hz
  exact eq_neg_of_add_eq_zero_left hz

theorem dir_support (f : Point d → ℝ) (i : Fin d) : tsupport (dir i f) ⊆ tsupport f :=
  tsupport_fderiv_apply_subset ℝ _

theorem pair_lap [NeZero d] (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hs : tsupport f ⊆ D.carrier) :
    pair D f (lap g) = pair D g (lap f) := by
  rw [funext (lap_sum hg),funext (lap_sum hf),
    pair_sum D _ hf (fun i => dir_smooth (dir_smooth hg i) i),
    pair_sum D _ hg (fun i => dir_smooth (dir_smooth hf i) i)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pair_dir hf (dir_smooth hg i) hs,pair_comm D (dir i g),
    pair_dir (dir_smooth hf i) hg ((dir_support f i).trans hs),neg_neg]

end NavierStokes.Observability.Heat
