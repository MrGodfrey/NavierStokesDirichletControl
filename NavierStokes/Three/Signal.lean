module

public import NavierStokes.Three.Angles
public import NavierStokes.Linear.SmoothingInjection
import Mathlib.Tactic.Ring

/-! Scalar injection and the associated outer oscillations at the two scales. -/

@[expose] public section

open Set Filter MeasureTheory
open scoped RealInnerProductSpace Distributions ContDiff
noncomputable section

namespace NavierStokes.Three

open Domain Stress.External.Rigid

variable {D : Domain 3} {Q : Set (Point 3)} {ι J : Type}

open Linear Linear.Smoothing Real

variable {a b δ A B : ℝ} {k : ℕ}

open Stress Stress.Line Stress.Osc

def phaseOffset (c : Bool) := if c then π/2 else 0

def factor (ν θ : ℝ) : Smooth (SpaceTime 3) :=
  ⟨fun z => cos (ν*z.1+θ), by change ContDiff ℝ ∞ _; fun_prop⟩

namespace Exterior

variable (M : Exterior D Q ι) (T : D.TubeWidth) (α : ι → Smooth ℝ) (δ : ℝ)

def amplitude (i : ι × Bool) : Smooth (SpaceTime 3) :=
  ⟨fun z => (α i.1).val z.1 * M.H i z.2,
    ((α i.1).regular.comp contDiff_fst).mul ((M.H i).contDiff.comp contDiff_snd)⟩

theorem amplitude_inside {I : Set ℝ} (i : ι × Bool)
    (hc : HasCompactSupport (α i.1).val) (hs : tsupport (α i.1).val ⊆ I) :
    Inside (I ×ˢ Q) (M.amplitude α i) := by
  have hu : tsupport (M.amplitude α i).val ⊆ tsupport (α i.1).val ×ˢ tsupport (M.H i) := by
    apply closure_minimal _ ((isClosed_tsupport _).prod (isClosed_tsupport _))
    rintro ⟨t,x⟩ hn
    change (α i.1).val t * M.H i x ≠ 0 at hn
    exact ⟨subset_closure (left_ne_zero_of_mul hn),subset_closure (right_ne_zero_of_mul hn)⟩
  exact ⟨(hc.prod (M.H i).hasCompactSupport).of_isClosed_subset (isClosed_tsupport _) hu,
    hu.trans (prod_mono hs (M.support i))⟩

variable [Fintype ι]

def exteriorInput : Smooth (SpaceTime 3) :=
  scalarHeat (∑ i : ι × Bool, factor ((M.n i.1:ℝ)/δ^2) (phaseOffset i.2) * M.amplitude α i)

theorem exteriorInput_inside {I : Set ℝ} (hc : ∀ i, HasCompactSupport (α i).val)
    (hs : ∀ i, tsupport (α i).val ⊆ I) : Inside (I ×ˢ Q) (M.exteriorInput α δ) := by
  apply heat_inside
  apply Inside.sum
  intro i
  have h := M.amplitude_inside α i (hc i.1) (hs i.1)
  have h' : Stress.Smooth.Supported (tsupport (M.amplitude α i).val)
      (factor ((M.n i.1:ℝ)/δ^2) (phaseOffset i.2) * M.amplitude α i) :=
    tsupport_mul_subset_right (f := (factor ((M.n i.1:ℝ)/δ^2) (phaseOffset i.2)).val)
      (g := (M.amplitude α i).val)
  exact ⟨h'.compact h.1,Set.Subset.trans h' h.2⟩

def outer (t : ℝ) (x : Point 3) : Point 3 :=
  ∑ i : ι × Bool, cos ((M.n i.1:ℝ)/δ^2*t + phaseOffset i.2) •
    (α i.1).val t • (M.A i x + δ • M.b T i x)

variable {I : Set ℝ} [Fintype J] (l : J → ℕ) (W : J → Wave D I Q 2)

def control (F : Smooth (SpaceTime 3)) :=
  F + M.exteriorInput α δ + injected l W (δ^4)

theorem control_inside {F : Smooth (SpaceTime 3)} (hf : Inside (I ×ˢ Q) F)
    (hc : ∀ i, HasCompactSupport (α i).val) (hs : ∀ i, tsupport (α i).val ⊆ I) :
    Inside (I ×ˢ Q) (M.control α δ l W F) :=
  (hf.add (M.exteriorInput_inside α δ hc hs)).add (injected_inside l W _)

end Exterior

end NavierStokes.Three
