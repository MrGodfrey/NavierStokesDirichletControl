module

public import NavierStokes.Layers.InnerCell
public import NavierStokes.Layers.SmallVent
import Mathlib.Tactic.Module

/-! # Physical lifting of a finite tangential cell and its harmonic correction -/

@[expose] public section
noncomputable section

open Set Filter
open scoped ContDiff Topology RealInnerProductSpace

namespace NavierStokes.Layers.Roster

open Domain Domain.TubeWidth

variable {d : ℕ} {D : Domain d} {ε : ℝ} {I : Type} [Fintype I]
  (R : Roster d ε I) (T : D.TubeWidth)

def physical : Family d := ∑ i,T.moving (R.a i) (R.f i)
def main : VectorSheet d := ∑ i,T.front (R.a i) (R.f i)
def tail : VectorSheet d := ∑ i,T.back (R.a i) (radialTail (R.f i))
def fast : VectorSheet d := ∑ i,T.front (R.a i) (dz (R.f i))
def extra : VectorSheet d := ∑ i,T.back (R.a i) (dz (radialTail (R.f i)))

theorem physical_spatial (ht : R.Tangent D) :
    T.Spatial ε (R.physical T) (R.main T) (R.tail T) (R.fast T) (R.extra T) :=
  Spatial.sum fun i => T.moving_spatial (R.smooth i) (R.support i) (ht i) (R.cell i)

theorem physical_quiet : TubeWidth.Quiet ε (R.physical T) :=
  TubeWidth.Quiet.sum fun i => T.moving_quiet (R.smooth i) (R.support i) (R.f i)

theorem physical_div (ht : R.Tangent D) {δ : ℝ} (hδ : 0 < δ) (t : ℝ)
    {x : Point d} (hx : x ∈ D.carrier) : Piola.div (R.physical T δ t) x = 0 := by
  have hd (i : I) := ((T.moving_ordered (I := Icc 0 ε) isCompact_Icc
    (R.smooth i) (ht i) (R.cell i)).spatial δ t).differentiable (by simp) x
  rw [Piola.div,physical,Finset.sum_apply,Finset.sum_apply,
    fderiv_sum (fun i _ => hd i),map_sum]
  exact Finset.sum_eq_zero fun i _ =>
    T.packet_div hδ (flow_slice (R.smooth i) t) (ht i t) (R.cell i) _ hx

theorem physical_heat (ht : R.Tangent D) :
    Pole (T.heatTerm ε (R.physical T)) (R.wallHeat T) := by
  have h (i : I) := T.moving_ordered (I := Icc 0 ε) isCompact_Icc
    (R.smooth i) (ht i) (R.cell i)
  rw [physical,T.heatTerm_sum h]
  exact Pole.sum (fun i => T.moving_pole (R.smooth i) (R.support i) (R.cell i))

theorem physical_wall (δ t : ℝ) {x : Point d} (hx : x ∈ frontier D.carrier) :
    R.physical T δ t x = R.trace t (t/δ^2) x +
      δ • (∑ i, (radialTail (R.f i) 0 (t/δ^2) * D.surfaceDiv (R.a i t) x) • T.inward x) := by
  simp only [physical,Finset.sum_apply,moving,T.packet_wall _ _ _ _ hx,trace,sheet,
    Finset.sum_add_distrib,mul_assoc,Finset.smul_sum,mul_smul]

def Linked (R : Roster d ε I) (D : Domain d) (b : FourierSum d I) :=
  D.OuterHarmonic ε b ∧ (∀ i, b.g i = radialTail (R.f i) 0) ∧
    ∀ i t, t ∈ Icc 0 ε → ∀ x ∈ frontier D.carrier,
      ⟪D.normal x,b.F i t x⟫ = D.surfaceDiv (R.a i t) x

include T in
omit [Fintype I] in
theorem link [NeZero d] (ht : R.Tangent D) : ∃ b, R.Linked D b := by
  choose H hR hP using fun i => T.supported_repair (R.smooth i) (ht i) (R.support i)
  refine ⟨⟨fun i => (H i).R,fun i => radialTail (R.f i) 0,fun i => (H i).field,
    fun i => (R.cell i).radialTail_spec.1.section_trig 0⟩,?_,fun _ => rfl,fun i => (H i).normal⟩
  intro i
  refine ⟨hR i,fun t ht => ⟨(flow_slice (H i).field t).contDiffOn,fun x hx => ?_⟩,
    (H i).P,(H i).pressure,hP i,(H i).grad⟩
  have h := (H i).sol t ht x hx
  rw [Piola.div_coords ((flow_slice (H i).field t).differentiable (by simp) x)] at h
  exact h

theorem wall_link {b : FourierSum d I} (h : R.Linked D b)
    (δ : ℝ) {t : ℝ} (ht : t ∈ Icc 0 ε) {x : Point d} (hx : x ∈ frontier D.carrier) :
    R.physical T δ t x + δ • b.run δ t x =
      R.trace t (t/δ^2) x +
        δ • wallProjection (D.normalExtension x) (b.run δ t x) := by
  rw [R.physical_wall T δ t hx,add_assoc,← smul_add]
  congr 2
  rw [wallProjection_apply,D.normalExtension_eq hx]
  simp only [FourierSum.run,FourierSum.eval,inner_sum,real_inner_smul_right,
    h.2.1,fun i => h.2.2 i t ht x hx,T.inward_wall hx,Finset.sum_smul,smul_neg,
    Finset.sum_neg_distrib]
  abel

end NavierStokes.Layers.Roster
