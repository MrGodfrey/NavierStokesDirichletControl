module

public import NavierStokes.BoundaryDirection.Field
public import NavierStokes.Layers.QuantOrders
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Expansion of the heat operator on the nonlinear layers -/

@[expose] public section

open Set Filter
open scoped ContDiff RealInnerProductSpace Topology
noncomputable section

namespace NavierStokes.BoundaryDirection

open Domain Linear NormalWave Layers

variable {d : ℕ} {D : Domain d} {T : D.TubeWidth} {J I : Set ℝ} {k : ℕ}
    {A B : ℝ} {F G : SpaceTime d → Point d} {ι : Type} [Fintype ι]
    {u v x : Point d} {f : Profile} (s : T.Sample I)

def thermal (F : SpaceTime d → Point d) := T.thermal (sectionAt F) s.t s.x

theorem thermal_add (hf : ContDiff ℝ ∞ F) (hg : ContDiff ℝ ∞ G) :
    thermal s (F+G) = thermal s F + thermal s G :=
  T.thermal_sum (A := sectionAt F) (B := sectionAt G) hf hg s.t s.inside

theorem thermal_smul (hf : ContDiff ℝ ∞ F) (r : ℝ) :
    thermal s (r • F) = r • thermal s F :=
  T.thermal_smul (A := sectionAt F) hf s.t s.inside r

theorem main_transport {a : Point d → ℝ} {b : Point d → Point d} (hx : x ∈ T.tube) :
    T.mainWeight (fun y => a y • b y) x = a (T.foot x) • T.mainWeight b x := by
  rw [TubeWidth.mainWeight,TubeWidth.mainWeight,(T.extend_eq _ hx).self_of_nhds,
    (T.extend_eq _ hx).self_of_nhds]
  simp only [TubeWidth.layer,TubeWidth.sample,TubeWidth.mainJet,map_smul]
  rw [smul_comm]

structure Thermal (F : SpaceTime d → Point d) (V : Point d) (R : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ F
  estimate : ‖s.δ • thermal s F - s.δ⁻¹ • V‖ ≤ R

variable {s}

theorem Thermal.add (h : Thermal s F u A) (g : Thermal s G v B) :
    Thermal s (F+G) (u+v) (A+B) := by
  refine ⟨h.smooth.add g.smooth,?_⟩
  rw [thermal_add _ h.smooth g.smooth,smul_add,smul_add,add_sub_add_comm]
  exact (norm_add_le _ _).trans (add_le_add h.estimate g.estimate)

theorem Thermal.sum {F : ι → SpaceTime d → Point d} {V : ι → Point d}
    (h : ∀ i, Thermal s (F i) (V i) B) :
    Thermal s (∑ i, F i) (∑ i, V i) (Fintype.card ι*B) := by
  classical
  rw [← Finset.card_univ]
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty,Finset.sum_empty,Finset.card_empty,Nat.cast_zero,zero_mul]
    refine ⟨contDiff_const,?_⟩
    have hv : sectionAt (0 : SpaceTime d → Point d) s.t = fun _ => 0 := rfl
    simp [thermal,TubeWidth.thermal,hv,D.vectorLaplace_eq _ s.inside]
    exact Or.inr (deriv_const _ (0 : Point d))
  | @insert i t hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi,Finset.card_insert_of_notMem hi,
      Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm _ B]
    exact (h i).add ih

theorem quant_event {E : Type*} [NormedAddCommGroup E]
    {F : TubeWidth.Flow d → T.Sample univ → E} (h : T.QuantDecay k F) :
    ∀ᶠ p in rates, ∀ {A : TubeWidth.Flow d} {B : ℝ}, ContDiff ℝ ∞ A.uncurry →
      0 ≤ B → OnClosure D k A.uncurry B →
      ∀ {I : Set ℝ} (s : T.Sample I), ‖F A s.whole‖ ≤ major p s.z * B := by
  obtain ⟨r,hr,hq,hf⟩ := h
  filter_upwards [rates_large r.1,rates_small hq] with p hp hp' A B ha hb he I s
  exact (hf ha hb he s.whole).trans (mul_le_mul_of_nonneg_right
    (major_mono s.zpos.le hr hp hp') hb)

theorem heat_event (T : D.TubeWidth) (hf : Cell f) :
    ∀ᶠ p in rates, ∀ {J : Set ℝ} {k : ℕ} {B : ℝ} {F : SpaceTime d → Point d},
    3 ≤ k → 0 ≤ B → ∀ X : Linked D J k B F, ∀ {I : Set ℝ} (s : T.Sample I),
      Thermal s (X.closed T f s.δ)
        (heat f s.z s.angle • T.mainWeight (sectionAt F s.t) s.x) (2 * (major p s.z * B)) := by
  let g := vent (radialTail f 0)
  have hg : Cell g := (hf.radialTail_spec.1.section_trig 0).vent_mem
  filter_upwards [quant_event (T.moving_first_quant hf),quant_event (T.moving_second_quant hg)]
    with p hp hq J k B F hk hB X I s
  have h := hp (A := sectionAt F) X.main.smooth hB (X.main.lower hk).bound s
  have g' := hq (A := sectionAt (along D X.outer.U)) X.repair.smooth hB
    (X.repair.lower hk).bound s
  refine ⟨(X.regular T hf _).1,?_⟩
  rw [Linked.closed,thermal_add _ (packet_active T X.main hf _).1
    (G := s.δ • packet T (along D X.outer.U) g s.δ) ((packet_active T X.repair hg s.δ).1.const_smul s.δ),
    thermal_smul _ (packet_active T X.repair hg _).1,smul_add,add_sub_right_comm,
    smul_smul s.δ⁻¹, mul_comm s.δ⁻¹ (heat f s.z s.angle),two_mul]
  exact (norm_add_le _ _).trans (add_le_add h g')

end NavierStokes.BoundaryDirection
