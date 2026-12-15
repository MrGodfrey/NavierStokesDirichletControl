module

public import NavierStokes.BoundaryLocal.Transport
import Mathlib.Tactic.Abel

/-! # Restriction of the full momentum equation, including its pressure -/

@[expose] public section

open Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section

namespace NavierStokes.Linear.Boundary

open Domain

variable {d : ℕ} {D : Domain d} {Γ : Set (Point d)} (E : D.Enlargement Γ)
    {G : Background d} {t : ℝ}

theorem extend_component (u : D.Velocity) (i : Fin d) :
    E.G.componentBulk i (E.extend u) = E.extend (D.componentBulk i u) := by
  let f := D.carrier.indicator fun x => u x i
  have hf : ⇑(D.componentBulk i u) =ᵐ[D.bulk] f := by
    filter_upwards [D.componentBulk_ae i u,ae_restrict_mem D.isOpen.measurableSet] with x he hx
    exact he.trans (indicator_of_mem hx (fun y => u y i)).symm
  apply Lp.ext
  filter_upwards [E.G.componentBulk_ae i (E.extend u),E.extend_ae u,
    E.extend_ae_eq hf (fun x hx => indicator_of_notMem hx _)] with x he hu h
  rw [he,hu,h]
  by_cases hx : x ∈ D.carrier <;> simp [f,hx]

theorem extend_divergence (z : D.Jet (Point d)) :
    E.G.traceDerivs (E.extendJet z).snd = E.extend (D.traceDerivs z.snd) := by
  rw [E.G.traceDerivs_eq_sum,D.traceDerivs_eq_sum,map_sum]
  exact Finset.sum_congr rfl fun i _ => extend_component E (z.snd i) i

theorem inner_pressure (p : E.G.Bulk ℝ) (q : D.Bulk ℝ) :
    ⟪p,E.extend q⟫ = ⟪E.restrict p,q⟫ := by
  rw [L2.inner_def,L2.inner_def,← E.indicator_integral (fun x => ⟪E.restrict p x,q x⟫)]
  apply integral_congr_ae
  have hr := (ae_restrict_iff' (μ := E.G.bulk) (s := D.carrier)
    (p := fun x => E.restrict p x = p x) D.isOpen.measurableSet).mp
    (by unfold bulk;rw [Measure.restrict_restrict_of_subset E.sub];exact E.restrict_ae p)
  filter_upwards [hr,E.extend_ae q] with x hp hq
  rw [hq]
  by_cases hx : x ∈ D.carrier
  · rw [indicator_of_mem hx,indicator_of_mem hx,hp hx]
  rw [indicator_of_notMem hx,indicator_of_notMem hx,inner_zero_right]

theorem inner_viscous (u : E.G.Jet (Point d)) (z : D.Jet (Point d)) :
    ⟪u.snd,(E.extendJet z).snd⟫ = ⟪(E.restrictJet u).snd,z.snd⟫ := by
  rw [PiLp.inner_apply,PiLp.inner_apply]
  exact Finset.sum_congr rfl fun i _ => E.inner_extend (z.snd i) (u.snd i)

/-- Pointwise in time, tested against every zero-trace H¹ vector field. -/
def MomentumAt (D : Domain d) (G : Background d) (t : ℝ) (u : D.Jet (Point d))
    (e : D.Velocity) (p : D.Bulk ℝ) (f : D.Velocity) : Prop :=
  ∀ z : D.H10Graph, ⟪u.snd,z.val.snd⟫ - ⟪p,D.traceDerivs z.val.snd⟫ =
    ⟪f - transport D G t u - e,z.val.fst⟫

theorem MomentumAt.restrict {u : E.G.Jet (Point d)} {e f : E.G.Velocity} {p : E.G.Bulk ℝ}
    (H : MomentumAt E.G G t u e p f) :
    MomentumAt D G t (E.restrictJet u) (E.restrict e) (E.restrict p) (E.restrict f) := by
  intro z
  let Z : E.G.H10Graph := ⟨E.extendJet z.val,E.extend_closure z.property⟩
  have h := H Z
  change ⟪u.snd,(E.extendJet z.val).snd⟫ -
    ⟪p,E.G.traceDerivs (E.extendJet z.val).snd⟫ =
    ⟪f - transport E.G G t u - e,E.extend z.val.fst⟫ at h
  rw [inner_viscous,extend_divergence,inner_pressure,E.inner_extend,map_sub,map_sub,
    restrict_transport] at h
  exact h

end NavierStokes.Linear.Boundary
