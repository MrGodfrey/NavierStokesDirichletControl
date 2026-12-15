module

public import NavierStokes.Observability.AmbientFlow
import Mathlib.Tactic.Linarith

/-!
# Realizing Sobolev bounds by classical component derivatives

Each order is estimated with the actual component of the Sobolev
representative. Equalities of time derivatives use interior times only.
-/

@[expose] public section

open Set MeasureTheory Filter InnerProductSpace
open scoped ContDiff Topology RealInnerProductSpace

noncomputable section

namespace NavierStokes.Observability.Heat

variable {d : ℕ} {D : Domain d}

open Linear

variable {B : Background d} {w : ℝ → D.VGraph} {l t K M : ℝ}
    {x : Point d} {y : D.VGraph} {e : D.Path} {J : Jets D}

theorem L2Jet.of_vector {k : ℕ} {z : D.vectorSobolev k} {f : Point d → ℝ}
    (i : Fin d) (hf : ContDiff ℝ ∞ f)
    (hz : ∀ᵐ x ∂D.bulk, D.vectorSobolevEmbed k z x i = f x) (h : ‖z‖^2 ≤ K) :
    L2Jet D k K f := by
  refine L2Jet.of_rep (z := z i) hf ?_ ((pow_le_pow_left₀ (norm_nonneg _)
    (norm_le_pi_norm z i) 2).trans h)
  rw [← D.component_vectorSobolevEmbed]
  exact (D.componentBulk_ae _ _).trans hz

namespace Ambient

variable [NeZero d] (F : Ambient D B w l)

def slab (hB : DriftBounds D B l M) (hd : d = 2 ∨ d = 3)
    (hw : Linear.Solution (V := D.VGraph) (H := D.Velocity)
      D.massInclusion (B.backward D) 0 l y 0 w e) (hJ : J.Represents B w l) :
    Slab D M l where
  B := columns B
  u := F.u
  p := F.p
  K := J.energy
  background := columns_regular B isOpen_Ioo
  velocity := F.velocity
  pressure := F.pressure
  coeff := hB.space
  coeffTime := hB.time
  uJet := by
    intro t ht i
    refine L2Jet.of_vector (z := J.u t) i ((F.velocity i).slice ht) ?_ ?_
    · rw [hJ.u_eq t ht]
      filter_upwards [F.ae hd hw ht] with x hx using (hx i).symm
    · unfold Jets.energy
      linarith only [sq_nonneg ‖J.p t‖,sq_nonneg ‖J.ut t‖,sq_nonneg ‖J.pt t‖]
  TJet := by
    intro t ht i
    refine L2Jet.of_vector (z := J.ut t) i ((F.velocity i).time_smooth.slice ht) ?_ ?_
    · filter_upwards [hJ.ut_eq t ht,ae_restrict_mem D.isOpen.measurableSet] with x he hx
      exact (he i).trans (F.ut_eq ht (subset_closure hx) i).symm
    · unfold Jets.energy
      linarith only [sq_nonneg ‖J.u t‖,sq_nonneg ‖J.p t‖,sq_nonneg ‖J.pt t‖]
  pJet := by
    intro t ht
    refine L2Jet.of_rep (z := J.p t) (F.pressure.slice ht) ?_ ?_
    · filter_upwards [hJ.p_eq t ht,ae_restrict_mem D.isOpen.measurableSet] with x he hx
      exact he.trans (F.p_eq t ht x (subset_closure hx)).symm
    · unfold Jets.energy
      linarith only [sq_nonneg ‖J.u t‖,sq_nonneg ‖J.ut t‖,sq_nonneg ‖J.pt t‖]
  PJet := by
    intro t ht
    refine L2Jet.of_rep (z := J.pt t) (F.pressure.time_smooth.slice ht) ?_ ?_
    · filter_upwards [hJ.pt_eq t ht,ae_restrict_mem D.isOpen.measurableSet] with x he hx
      exact he.trans (F.pt_eq ht (subset_closure hx)).symm
    · unfold Jets.energy
      linarith only [sq_nonneg ‖J.u t‖,sq_nonneg ‖J.p t‖,sq_nonneg ‖J.ut t‖]
  physical := fun _ ht => F.physical hd hw ht
  div := fun _ ht => F.solenoidal hd hw ht
  wall := fun _ ht i _ hx => F.wall hd hw ht i hx

end Ambient

end NavierStokes.Observability.Heat
