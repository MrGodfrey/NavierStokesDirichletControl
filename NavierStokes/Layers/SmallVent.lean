module

public import NavierStokes.Layers.SmallSupported
public import NavierStokes.Potential.MotionLift
import Mathlib.Tactic.Module

/-! # The final zero-flux tail and the tangential repair amplitude -/

@[expose] public section
noncomputable section

open Set Filter
open scoped ContDiff Topology RealInnerProductSpace

namespace NavierStokes.Layers

def ventTail (a : Osc) (z θ : ℝ) := z * (mode 0 (damp 1) z θ * a θ)

def vent (a : Osc) : Profile := (-1:ℝ) • dz (ventTail a)

variable {a : Osc}

theorem Trig.ventTail_mem (ha : Trig a) : Cell (ventTail a) :=
  ((Cell.basic 0 (Damped.damped (μ := 1) (by simp))).times_trig ha).times_z

theorem Trig.vent_mem (ha : Trig a) : Cell (vent a) := ha.ventTail_mem.dz_mem.scale _

theorem Trig.vent_wall (ha : Trig a) (θ : ℝ) : vent a 0 θ = -a θ := by
  unfold vent ventTail
  rw [dz_times ((Cell.basic 0 (Damped.damped (μ := 1) (by simp))).times_trig ha)]
  simp [mode,wave,phase]

theorem Trig.vent_flux (ha : Trig a) (θ : ℝ) : radialTail (vent a) 0 θ = 0 := by
  have he : radialTail (vent a) = ventTail a :=
    ha.vent_mem.tail_unique ha.ventTail_mem (by intro z η; simp [vent])
  rw [he,ventTail,zero_mul]

end NavierStokes.Layers

namespace NavierStokes.Domain.TubeWidth

open Layers

variable {d : ℕ} {D : Domain d} (T : D.TubeWidth) {I Z : Set ℝ}
  {A : Flow d} {f : Profile} {g : Osc}

def tau (H : Repair D I A) (t : ℝ) := T.traceLift (projected D H.R t)

theorem tau_smooth (H : Repair D I A) : ContDiff ℝ ∞ (T.tau H).uncurry :=
  T.traceLift_family (b := projected D H.R)
    (fun i => (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp_contDiffOn
      (projected_smooth D H.field).contDiffOn)

theorem tau_tangent (H : Repair D I A) (t : ℝ) (x : Point d) (hx : x ∈ frontier D.carrier) :
    ⟪D.normal x,T.tau H t x⟫ = 0 := by
  rw [tau,T.traceLift_wall _ hx]
  exact projected_tangent D H.R t x hx

theorem tau_zero (H : Repair D I A) {t : ℝ} (ht : t ∈ I) (hz : A t = 0) :
    T.tau H t = 0 := by
  rw [tau,← T.traceLift_zero_field]
  apply T.traceLift_congr (flow_slice (projected_smooth D H.field) t).contDiffOn contDiffOn_const
  intro x hx
  simp [projected,H.zero t ht hz x (frontier_subset_closure hx)]

theorem tau_wall (H : Repair D I A) {t : ℝ} (ht : t ∈ I) {x : Point d}
    (hx : x ∈ frontier D.carrier) :
    T.tau H t x = H.R t x + D.surfaceDiv (A t) x • T.inward x := by
  rw [tau,T.traceLift_wall _ hx,projected,D.normalExtension_eq hx,H.normal _ ht _ hx,
    T.inward_wall hx,smul_neg,sub_eq_add_neg]

theorem patch_moving (hi : IsCompact I) (hZ : Z ⊆ I)
    (hs : ContDiff ℝ ∞ A.uncurry)
    (ht : ∀ t, ∀ y ∈ frontier D.carrier, ⟪D.normal y,A t y⟫ = 0)
    (hz : ∀ t ∈ Z, A t = 0) (hf : Cell f) (H : Repair D I A)
    (m : ℝ → ℝ) (hm : ∀ δ, 0 < δ → δ ≤ 1 → ‖m δ‖ ≤ 1) :
    T.Patch I Z (fun δ => m δ • T.moving A f δ)
      (H.oscillate m (radialTail f 0))
      (fun δ t x => (m δ * f 0 (t/δ^2)) • A t x +
        (δ * m δ * radialTail f 0 (t/δ^2)) • T.tau H t x) := by
  have h := T.moving_ordered hi hs ht hf
  refine ⟨⟨fun δ => (contDiff_const (c := m δ)).smul (h.smooth δ),
    fun δ t x hx => by simp [h.off _ _ _ hx]⟩,
    H.oscillate_outer hi (hf.radialTail_spec.1.section_trig _) hm,?_,?_,?_⟩
  · intro δ hδ t x hx
    rw [Pi.smul_apply,Piola.div,fderiv_const_smul ((h.spatial _ _).differentiable (by simp) x),
      map_smul,← Piola.div,moving,T.packet_div hδ (flow_slice hs t) (ht t) hf _ hx,smul_zero]
  · intro δ t hti x hx
    rw [Pi.smul_apply,Pi.smul_apply,moving,T.packet_wall _ _ _ _ hx,
      Potential.oscillate,Pi.smul_apply,T.tau_wall H hti hx]
    module
  · intro δ t hti x hx
    simp [T.moving_vanish hs (show EqOn (A t) 0 (closure D.carrier) by rw [hz t hti]; exact fun _ _ => rfl)
      f δ,Potential.oscillate,H.zero _ (hZ hti) (hz _ hti) _ hx]

theorem patch_vent (hi : IsCompact I) (hs : ContDiff ℝ ∞ A.uncurry)
    (ht : ∀ t, ∀ y ∈ frontier D.carrier, ⟪D.normal y,A t y⟫ = 0)
    (hz : ∀ t ∈ Z, A t = 0) (hg : Trig g) :
    T.Patch I Z (fun δ => δ^2 • T.moving A (vent g) δ) 0
      (fun δ t x => -(δ^2 * g (t/δ^2)) • A t x) := by
  have h := T.moving_ordered hi hs ht hg.vent_mem
  refine ⟨(T.second_balanced hi hs ht hg.vent_mem).toRegular,Outer.zero,?_,?_,?_⟩
  · intro δ hδ t x hx
    rw [Pi.smul_apply,Piola.div,fderiv_const_smul ((h.spatial _ _).differentiable (by simp) x),
      map_smul,← Piola.div,moving,T.packet_div hδ (flow_slice hs t) (ht t) hg.vent_mem _ hx,smul_zero]
  · intro δ t _ x hx
    rw [Pi.smul_apply,Pi.smul_apply,moving,T.packet_wall _ _ _ _ hx,hg.vent_wall,hg.vent_flux]
    simp [smul_smul]
  · intro δ t hti x _
    simp [T.moving_vanish hs (show EqOn (A t) 0 (closure D.carrier) by rw [hz t hti]; exact fun _ _ => rfl)
      (vent g) δ]

end NavierStokes.Domain.TubeWidth
