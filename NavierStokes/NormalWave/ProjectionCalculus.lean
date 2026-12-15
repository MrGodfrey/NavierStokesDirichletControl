module

public import NavierStokes.NormalWave.InteriorNeumann
public import NavierStokes.NormalWave.Demodulation
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Gradient and divergence estimates on the physical cylinder

Full space-time differentiability controls each spatial derivative and preserves vanishing time slices.
-/

@[expose] public section

open Set Filter
open scoped ContDiff RealInnerProductSpace Topology

noncomputable section

namespace NavierStokes.NormalWave

variable {d : ℕ}

open Linear Domain

variable {D : Domain d} {J : Set ℝ} {a b : SpaceTime d → ℝ} {F : SpaceTime d → Point d}
  {k n : ℕ} {A B : ℝ}

def gradField (a : SpaceTime d → ℝ) (z : SpaceTime d) :=
  gradient (sectionAt a z.1) z.2

def divField (F : SpaceTime d → Point d) (z : SpaceTime d) :=
  Piola.div (sectionAt F z.1) z.2

def coord (F : SpaceTime d → Point d) (i : Fin d) (z : SpaceTime d) := F z i

theorem coord_smooth (h : ContDiff ℝ ∞ F) (i : Fin d) :
    ContDiff ℝ ∞ (coord F i) := contDiff_euclidean.mp h i

theorem divField_eq (h : ContDiff ℝ ∞ F) :
    divField F = fun z => ∑ i, spatial i (coord F i) z := by
  funext z
  rcases z with ⟨t,x⟩
  rw [divField,Piola.div_coords ((section_smooth h t).differentiable (by simp) _)]
  exact Finset.sum_congr rfl fun i _ =>
    ((spatial_eq (coord_smooth h i) t x i).trans (grad_component _ _ _)).symm

theorem gradField_eq (h : ContDiff ℝ ∞ a) :
    gradField a = fun z => ∑ i, spatial i a z • axis i := by
  funext z
  rcases z with ⟨t,x⟩
  simp only [spatial_eq h,sum_axis]
  rfl

namespace Envelope

theorem lower {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : SpaceTime d → E} (h : Envelope D k f A) (hn : n ≤ k) :
    Envelope D n f A := ⟨h.smooth,fun z hz => (h.bound z hz).lower hn⟩

theorem real_mul (h : Envelope D k a A) (g : Envelope D k b B) :
    Envelope D k (fun z => a z * b z) (2^k*A*B) :=
  ⟨h.smooth.mul g.smooth,fun z hz =>
    jet_real_mul h.smooth g.smooth (h.bound z hz) (g.bound z hz)⟩

theorem component (h : Envelope D k F A) (i : Fin d) :
    Envelope D k (coord F i) A :=
  h.map (EuclideanSpace.proj i) (ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    fun x => by rw [one_mul]; exact PiLp.norm_apply_le x i)

theorem spatialDeriv (h : Envelope D (k+1) a A) (i : Fin d) :
    Envelope D k (spatial i a) A :=
  ⟨spatial_smooth h.smooth i,fun z hz => spatial_jet h.smooth (h.bound z hz) i⟩

theorem gradient (h : Envelope D (k+1) a A) : Envelope D k (gradField a) (d*A) := by
  rw [gradField_eq h.smooth]
  exact sum fun i => (h.spatialDeriv i).basis i

theorem divergence (h : Envelope D (k+1) F A) : Envelope D k (divField F) (d*A) := by
  rw [divField_eq h.smooth]
  exact sum fun i => (h.component i).spatialDeriv i

end Envelope

theorem Quiet.gradient (h : Quiet D J a) (ha : ContDiff ℝ ∞ a) : Quiet D J (gradField a) := by
  rw [gradField_eq ha]
  intro t ht x hx
  simp [spatial_zero_closure ha (h t ht) hx]

theorem Quiet.divergence (h : Quiet D J F) (hf : ContDiff ℝ ∞ F) : Quiet D J (divField F) := by
  rw [divField_eq hf]
  intro t ht x hx
  exact Finset.sum_eq_zero fun i _ =>
    spatial_zero_closure (coord_smooth hf i) (fun y hy => by simp [coord,h t ht y hy]) hx i

end NavierStokes.NormalWave
