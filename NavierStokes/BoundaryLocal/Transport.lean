module

public import NavierStokes.Linear.Drifts
public import NavierStokes.Spaces.EnlargeSobolev
public import NavierStokes.Spaces.EnlargeJet
import Mathlib.Tactic.Abel

/-! # Divergence of the symmetric product on general H¹ jets -/

@[expose] public section

open Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section

namespace NavierStokes.Linear.Boundary

open Domain Domain.High Stress

variable {d : ℕ} (D : Domain d) (G : Background d)

def columnProduct (a : Coeff d) (i j : Fin d) : D.Jet (Point d) →L[ℝ] D.Bulk ℝ :=
  ((coeffL2 D a ∘L PiLp.proj 2 (fun _ : Fin d => D.Bulk ℝ) j ∘L
      WithLp.sndL 2 ℝ (D.Bulk ℝ) (D.Derivs ℝ)) +
    (coeffL2 D (Smooth.D (axis j) a) ∘L WithLp.fstL 2 ℝ (D.Bulk ℝ) (D.Derivs ℝ))) ∘L
      D.componentJet i

theorem columnProduct_apply (a : Coeff d) (i j : Fin d) (u : D.Jet (Point d)) :
    columnProduct D a i j u = coeffL2 D a (D.componentBulk i (u.snd j)) +
      coeffL2 D (Smooth.D (axis j) a) (D.componentBulk i u.fst) := rfl

def transport (t : ℝ) : D.Jet (Point d) →L[ℝ] D.Velocity :=
  joinRows D.axisBulk fun i =>
    ∑ j, (columnProduct D (G.col j t) i j + columnProduct D (G.col i t) j j)

theorem transport_component (t : ℝ) (u : D.Jet (Point d)) (i : Fin d) :
    D.componentBulk i (transport D G t u) =
      ∑ j, (columnProduct D (G.col j t) i j u + columnProduct D (G.col i t) j j u) := by
  have he (A : Fin d → D.Jet (Point d) →L[ℝ] D.Bulk ℝ) :
      D.componentBulk i (joinRows D.axisBulk A u) = A i u := by
    rw [joinRows_apply,map_sum]
    simp [D.component_axisBulk]
  rw [transport,he,_root_.sum_apply]
  rfl

theorem forward_eq (t : ℝ) (u : D.VGraph) :
    G.forward D t u = D.massInclusion u - transport D G t u.val := by
  apply D.velocity_ext
  intro i
  rw [G.forward_component,map_sub,transport_component]
  rfl

variable {D} {Γ : Set (Point d)} (E : D.Enlargement Γ)

theorem restrict_coeff (a : Coeff d) (u : E.G.Bulk ℝ) :
    E.restrict (coeffL2 E.G a u) = coeffL2 D a (E.restrict u) := by
  apply Lp.ext
  filter_upwards [E.restrict_ae (coeffL2 E.G a u),E.restrict_ae u,
    (coeffL2_ae a u).filter_mono (ae_mono E.bulk_le),
    coeffL2_ae a (E.restrict u)] with x ht hs he hh
  rw [ht,hh,hs,he]

theorem restrict_columnProduct (a : Coeff d) (i j : Fin d) (u : E.G.Jet (Point d)) :
    E.restrict (columnProduct E.G a i j u) = columnProduct D a i j (E.restrictJet u) := by
  rw [columnProduct_apply,columnProduct_apply,map_add,E.restrictJet_snd,E.restrictJet_fst,
    restrict_coeff,restrict_coeff,E.restrict_component,E.restrict_component]

theorem restrict_transport (t : ℝ) (u : E.G.Jet (Point d)) :
    E.restrict (transport E.G G t u) = transport D G t (E.restrictJet u) := by
  apply D.velocity_ext
  intro i
  rw [E.restrict_component,transport_component,transport_component,map_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [map_add,restrict_columnProduct,restrict_columnProduct]

end NavierStokes.Linear.Boundary
