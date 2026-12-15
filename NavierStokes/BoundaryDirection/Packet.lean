module

public import NavierStokes.BoundaryDirection.Tangent
public import NavierStokes.NormalOuter.Sum
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity

/-! # Matching a separated layer with its harmonic outer coefficient -/

@[expose] public section

open Set Filter
open scoped ContDiff RealInnerProductSpace Topology
noncomputable section

namespace NavierStokes.BoundaryDirection

open Domain Linear NormalWave Layers

variable {d : ℕ} {D : Domain d} {J : Set ℝ} {k : ℕ} {B : ℝ}
  {F : SpaceTime d → Point d} {x : Point d} {f : Profile} {g : Osc}

def angular {E : Type*} [SMul ℝ E] (g : Osc) (V : SpaceTime d → E)
    (θ : ℝ) : SpaceTime d → E := g θ • V

theorem angular_odd (hg : ∀ θ, g (θ + Real.pi) = -g θ) (V : SpaceTime d → Point d) :
    NormalOuter.Anti (angular g V) := by
  intro θ
  rw [angular,angular,hg,neg_smul]

theorem OddPhase.tail (ho : OddPhase f) (hf : Cell f) (θ : ℝ) :
    radialTail f 0 (θ + Real.pi) = -radialTail f 0 θ := by
  rw [← hf.tail_integral _ le_rfl,← hf.tail_integral _ le_rfl]
  simp_rw [ho _ θ]
  rw [MeasureTheory.integral_neg]

theorem OddPhase.resonance (ho : OddPhase f) : OddPhase (resonant f) := by
  intro z θ
  simp [resonant,ho z θ]

theorem vent_odd (h : ∀ θ, g (θ + Real.pi) = -g θ) : OddPhase (vent g) := by
  have ht : OddPhase (ventTail g) := by
    intro z θ
    simp [ventTail,mode,Layers.wave,Layers.phase,h]
  intro z θ
  simp [vent,ht.dz_mem z θ]

def packet (T : D.TubeWidth) (F : SpaceTime d → Point d) (f : Profile) (δ : ℝ)
    (z : SpaceTime d) := T.moving (sectionAt F) f δ z.1 z.2

theorem packet_active (T : D.TubeWidth) (ha : Tangent D J k F B)
    (hf : Cell f) (δ : ℝ) :
    ContDiff ℝ ∞ (packet T F f δ) ∧ Quiet D J (packet T F f δ) := by
  refine ⟨(T.moving_ordered (A := sectionAt F) (isCompact_singleton (x := (0:ℝ)))
    ha.smooth ha.tangent hf).smooth δ,?_⟩
  intro t ht x _
  exact congrFun (T.moving_vanish (A := sectionAt F) ha.smooth
    (t := t) (fun y hy => ha.off t ht y hy) f δ) x

theorem packet_div (T : D.TubeWidth) (ha : Tangent D J k F B)
    (hf : Cell f) {δ : ℝ} (hδ : 0 < δ) (t : ℝ) (hx : x ∈ D.carrier) :
    Piola.div (sectionAt (packet T F f δ) t) x = 0 :=
  T.packet_div hδ (section_smooth ha.smooth t) (ha.tangent t) hf (t/δ^2) hx

theorem packet_vent (T : D.TubeWidth) (hg : Trig g) (F : SpaceTime d → Point d)
    (δ t : ℝ) (hx : x ∈ frontier D.carrier) :
    packet T F (vent g) δ (t,x) = -(g (t/δ^2) • F (t,x)) := by
  simp only [packet,TubeWidth.moving,T.packet_wall _ _ _ _ hx,hg.vent_flux,hg.vent_wall,
    zero_mul,mul_zero,zero_smul,neg_smul,add_zero,sectionAt]

abbrev Partner (D : Domain d) (J : Set ℝ) (k : ℕ) (B : ℝ) (F : SpaceTime d → Point d) :=
  SurfaceProjected D J k B (surface D F)

theorem partner_exists (D : Domain d) [NeZero d] (k : ℕ) :
    ∃ (n : ℕ) (C : ℝ), 1 ≤ C ∧ ∀ {J : Set ℝ} {F : SpaceTime d → Point d} {B : ℝ},
      IsCompact J → 0 ≤ B → Tangent D J n F B → Nonempty (Partner D J k (C*B) F) := by
  obtain ⟨n,C,hC,h⟩ := surfaceProjected_exists D k
  exact ⟨n,C,hC,fun hJ hB ha =>
    h _ hJ _ ha.smooth ha.tangent ha.off _ hB ha.bound⟩

namespace Partner

variable (P : Partner D J k B F)

theorem active : Active D J k P.U B := ⟨⟨P.smoothU,P.boundU⟩,P.zeroU⟩

theorem harmonic (hg : Trig g) {C : ℝ} (hc : ∀ θ, ‖g θ‖ ≤ C) :
    NormalOuter.Harmonic D J k (C*B) (angular g P.U) (angular g P.p) := by
  refine ⟨⟨(hg.smooth.comp contDiff_fst).smul (P.smoothU.comp contDiff_snd),?_,?_,?_⟩,
    (hg.smooth.comp contDiff_fst).smul (P.smoothP.comp contDiff_snd),?_⟩
  · intro θ t ht x hx
    rw [angular,Pi.smul_apply,P.zeroU t ht _ hx,smul_zero]
  · intro θ z hz
    exact (jet_scale P.smoothU.contDiffAt (P.boundU z hz) (g θ)).mono
      (mul_le_mul_of_nonneg_right (hc θ) (P.boundU z hz).nonneg)
  · intro θ t x hx
    change Piola.div (g θ • sectionAt P.U t) x = _
    rw [NormalOuter.div_smul (section_smooth P.smoothU t),P.div _ _ hx,mul_zero]
  intro θ t x hx
  change gradient (g θ • sectionAt P.p t) x = g θ • P.U (t,x)
  rw [NormalOuter.grad_smul (section_smooth P.smoothP t),P.identity _ _ (subset_closure hx)]

theorem linked (T : D.TubeWidth) (f : Profile) (δ t : ℝ) (hx : x ∈ frontier D.carrier) :
    packet T F f δ (t,x) + δ • angular (radialTail f 0) P.U (t/δ^2) (t,x) =
      f 0 (t/δ^2) • F (t,x) + δ • (radialTail f 0 (t/δ^2) • along D P.U (t,x)) := by
  simp only [packet,TubeWidth.moving,T.packet_wall _ _ _ _ hx,angular,Pi.smul_apply,along,
    D.normalExtension_eq hx,project_apply,P.normal _ _ hx,surface,T.inward_wall hx,sectionAt]
  module

theorem closed (T : D.TubeWidth) (hf : Cell f) (δ t : ℝ) (hx : x ∈ frontier D.carrier) :
    packet T F f δ (t,x) + δ • angular (radialTail f 0) P.U (t/δ^2) (t,x) +
        δ • packet T (along D P.U) (vent (radialTail f 0)) δ (t,x) =
      f 0 (t/δ^2) • F (t,x) := by
  rw [P.linked T f δ t hx,packet_vent T (hf.radialTail_spec.1.section_trig 0) _ _ _ hx,
    smul_neg,add_neg_cancel_right]

end Partner
end NavierStokes.BoundaryDirection
