module

public import NavierStokes.Observability.AdjointSlice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Classical adjoint solutions on an open time slab

Time regularity is required only at interior times. The primitive
estimate has no endpoint conditions. The K input is a majorant of the
finite Sobolev energies and is integrated with the regularity weight.
-/

@[expose] public section

open Set MeasureTheory Filter InnerProductSpace
open scoped ContDiff Topology RealInnerProductSpace

noncomputable section

namespace NavierStokes.Observability.Heat

variable {d : ℕ} {D : Domain d}

variable {O : Domain d} {M L l s : ℝ} {W : Set (Point d)} {χ : Point d → ℝ}

/-- A classical adjoint field together with its time-dependent Sobolev
energy bound. The positive constant controlling B is independent of time. -/
structure Slab (D : Domain d) (M l : ℝ) where
  B : ℝ → Components d
  u : ℝ → Components d
  p : ℝ → Point d → ℝ
  K : ℝ → ℝ
  background : ∀ i, Regular (Ioo 0 l) (fun t => B t i)
  velocity : ∀ i, Regular (Ioo 0 l) (fun t => u t i)
  pressure : Regular (Ioo 0 l) p
  coeff : ∀ t ∈ Ioo 0 l, ∀ i, CoeffJet D 3 M (B t i)
  coeffTime : ∀ t ∈ Ioo 0 l, ∀ i, CoeffJet D 1 M (componentTime B t i)
  uJet : ∀ t ∈ Ioo 0 l, ∀ i, L2Jet D 3 (K t) (u t i)
  TJet : ∀ t ∈ Ioo 0 l, ∀ i, L2Jet D 2 (K t) (componentTime u t i)
  pJet : ∀ t ∈ Ioo 0 l, L2Jet D 3 (K t) (p t)
  PJet : ∀ t ∈ Ioo 0 l, L2Jet D 1 (K t) (dt p t)
  physical : ∀ t ∈ Ioo 0 l, PhysicalMomentum D (B t) (u t) (componentTime u t) (p t)
  div : ∀ t ∈ Ioo 0 l, SolenoidalOn D (u t)
  wall : ∀ t ∈ Ioo 0 l, ∀ i, ∀ x ∈ frontier D.carrier, u t i x = 0

namespace Slab

variable (S : Slab D M l) {t : ℝ}

def sliceAt (ht : t ∈ Ioo 0 l) : Slice D M where
  B := S.B t
  V := componentTime S.B t
  u := S.u t
  T := componentTime S.u t
  p := S.p t
  P := dt S.p t
  K := S.K t
  coeff := S.coeff t ht
  coeffTime := S.coeffTime t ht
  uJet := S.uJet t ht
  TJet := S.TJet t ht
  pJet := S.pJet t ht
  PJet := S.PJet t ht
  physical := S.physical t ht
  div := S.div t ht
  divTime := solenoidal_time S.velocity isOpen_Ioo S.div ht

def shifted (t : ℝ) := shiftPressure (S.B t) (S.u t) (S.p t)

theorem shifted_regular : Regular (Ioo 0 l) S.shifted :=
  shift_regular S.background S.velocity S.pressure

theorem shifted_time (ht : t ∈ Ioo 0 l) :
    dt S.shifted t = (S.sliceAt ht).shiftedTime :=
  shift_time S.background S.velocity S.pressure ht

def gradMass (O : Domain d) (t : ℝ) := ∫ x, ‖gradient (S.shifted t) x‖^2 ∂O.bulk

def obs (W : Set (Point d)) (t : ℝ) := velocityObservation D W (S.u t)

def weightedK (L s t : ℝ) := pQ L (q s l t) * S.K t

def weightedGrad (O : Domain d) (L s t : ℝ) := pW L (q s l t) * S.gradMass O t

theorem weightedK_nonneg (L s : ℝ) (ht : t ∈ Ioo 0 l) : 0 ≤ S.weightedK L s t :=
  mul_nonneg (by unfold pQ; positivity) (S.pJet t ht).nonneg

theorem weightedGrad_nonneg (O : Domain d) (L s t : ℝ) : 0 ≤ S.weightedGrad O L s t :=
  mul_nonneg (by unfold pW; positivity) (integral_nonneg fun _ => sq_nonneg _)

theorem obs_nonneg (W : Set (Point d)) (t : ℝ) : 0 ≤ S.obs W t :=
  velocityObservation_nonneg _ _ _

/-- The local pressure gradient can be removed for every time slab in
the family with one choice of constant. -/
theorem local_control [NeZero d] (M : ℝ) (ho : O.carrier ⊆ D.carrier)
    (hW : W ⊆ D.carrier) (hχ : ContDiff ℝ ∞ χ) (hn : ∀ x, 0 ≤ χ x)
    (hc : ∀ x ∈ O.carrier, χ x = 1) (hs : tsupport χ ⊆ W) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {l L s : ℝ} (S : Slab D M l), 8 ≤ L → 0 < l →
      l^4+l^8 ≤ s → IntegrableOn (S.weightedK L s) (Ioc 0 l) →
      IntegrableOn (S.obs W) (Ioc 0 l) →
      IntegrableOn (S.weightedGrad O L s) (Ioc 0 l) ∧
      (∫ t in Ioc 0 l, S.weightedGrad O L s t) ≤
        2 * ((∫ t in Ioc 0 l, S.weightedK L s t) +
          clipCost L C * (∫ t in Ioc 0 l, S.obs W t)) := by
  obtain ⟨C,hC,h⟩ := Slice.local_bound M ho hW hχ hn hc hs
  refine ⟨C,hC,?_⟩
  intro l L s S hL hl hq hi hv
  refine pressure_transfer (G := S.gradMass O) (K := S.K) hL hl hq
    (S.shifted_regular.grad_mass O) (fun _ _ => integral_nonneg fun _ => sq_nonneg _)
    (fun _ ht => primitive_deriv D S.velocity S.shifted_regular hχ ht)
    (correction_cont D S.velocity S.shifted_regular hχ)
    (fun t ht => (S.pJet t ht).nonneg) (fun t _ => S.obs_nonneg W t) hi hv hC ?_
  intro t ht
  unfold pCorrection
  rw [S.shifted_time ht]
  exact h (S.sliceAt ht)

end Slab

end NavierStokes.Observability.Heat
