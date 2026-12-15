module

public import NavierStokes.Stress.OscPressure
import Mathlib.Tactic.Ring

@[expose] public section

namespace NavierStokes.Stress.Osc

noncomputable section

open Set Smooth Filter Topology
open scoped ContDiff RealInnerProductSpace Distributions

open Domain Line

variable {d : ℕ} {D : Domain d} {I : Set ℝ} {Q : Set (Point d)} {j : Fin d}

open Layers

variable {ι : Type} [Fintype ι] {a b δ C κ : ℝ} {W : ι → Wave D (Ioo a b) Q j}
    {U : Field d} {n : ι → ℕ} {P : Projections W U}

abbrev Response (n : ι → ℕ) (P : Projections W U) (δ C κ : ℝ) :=
  SmallResponse D a b n (fun i => (W i).A) (corrector n P) δ C κ

def body (n : ι → ℕ) (W : ι → Wave D I Q j) (δ : ℝ)
    (f : Fin d → Smooth (SpaceTime d)) (pc : Smooth (SpaceTime d)) : Field d :=
  fun t x => assemble (corrected f W pc) t x + atTime (injected n W δ) t x • axis j

variable (S : Response n P δ C κ) (p : Scalar d) (pc : Smooth (SpaceTime d))

def offset : Field d := S.R + fast (corrector n P) δ
def outer : Field d := U + signal n W δ + offset S
def approx : Field d := outer S + S.L

def pressure : Scalar d :=
  fun t => basePressure n P δ p pc t - atTime (repairPressure S) t

theorem offset_regular : Regular (offset S) := regular_add S.repair (fast_smooth _ _)
theorem outer_regular (hu : Regular U) : Regular (outer S) :=
  regular_add (regular_add hu (signal_regular _ _ _)) (offset_regular S)
theorem approx_regular (hu : Regular U) : Regular (approx S) :=
  regular_add (outer_regular S hu) S.layer

theorem pressure_regular (hp : ContDiff ℝ ∞ (Function.uncurry p)) :
    ContDiff ℝ ∞ (Function.uncurry (pressure S p pc)) :=
  (basePressure_smooth n P δ p pc hp).sub (regular (repairPressure S))

def outerError : Field d := fun t x =>
  δ^2 • slowHeat D (corrector n P) t (angle δ t) x +
  (transport (outer S) t x - transport (U+signal n W δ) t x)

def collarError : Field d := fun t x =>
  heat D S.L t x + fderiv ℝ (outer S t) x (S.L t x) +
    fderiv ℝ (S.L t) x (outer S t x + S.L t x)

theorem outer_balance (hn : ∀ i, 0 < n i) (hi : Function.Injective n) (hu : Regular U)
    (hp : ContDiff ℝ ∞ (Function.uncurry p)) (hδ : 0 < δ)
    {t : ℝ} (ht : t ∈ Ioo a b) {x : Point d} (hx : x ∈ D.carrier) :
    D.pointNS (outer S) (pressure S p pc) t x =
      D.pointNS U p t x + (∑ i, Domain.meanForce ((W i).A t) x) +
        gradient (atTime pc t) x + atTime (injected n W δ) t x • axis j + outerError S t x := by
  have h₁ := regular_add hu (signal_regular n W δ)
  have h₂ := scalar_slice (basePressure_smooth n P δ p pc hp) t
  rw [← base_balance n P δ p pc hn hi hu hp t hx,pointNS_eq,pointNS_eq,
    pressure,grad_sub h₂ (atTime_smooth _ _),outerError,outer,
    heat_add_field h₁ (offset_regular S) t hx,offset,heat_add_field S.repair (fast_smooth _ _) t hx,
    repair_heat S ht hx,fast_heat _ _ hδ t hx]
  abel

theorem collar_balance (hu : Regular U) (t : ℝ) {x : Point d} (hx : x ∈ D.carrier) :
    D.pointNS (approx S) p t x = D.pointNS (outer S) p t x + collarError S t x := by
  rw [pointNS_eq,pointNS_eq,approx,heat_add_field (outer_regular S hu) S.layer t hx,
    transport_add (outer_regular S hu) S.layer,collarError,map_add]
  unfold transport mixed
  abel

theorem expansion (hn : ∀ i, 0 < n i) (hi : Function.Injective n) (hu : Regular U)
    (hp : ContDiff ℝ ∞ (Function.uncurry p)) (hδ : 0 < δ)
    {t : ℝ} (ht : t ∈ Ioo a b) {x : Point d} (hx : x ∈ D.carrier)
    {f : Fin d → Smooth (SpaceTime d)} (he : D.pointNS U p t x = assemble f t x) :
    D.pointNS (approx S) (pressure S p pc) t x =
      body n W δ f pc t x + (outerError S t x + collarError S t x) := by
  rw [collar_balance S _ hu t hx,outer_balance S p pc hn hi hu hp hδ ht hx,he,
    body,corrected_eq f W pc t hx,add_assoc _ (outerError S t x)]

end
end NavierStokes.Stress.Osc
