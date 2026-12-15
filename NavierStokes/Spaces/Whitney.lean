module

public import NavierStokes.Spaces.WhitneyTime
import Mathlib.Tactic.Linarith

/-!
# Smooth ambient extensions on the closed domain and on closed space-time cylinders

The extensions agree everywhere on the closed set and may be supported
inside any prescribed open neighborhood. No extension of the differential
equation or of a constraint outside the closed set is asserted.
-/

@[expose] public section

open Set
open scoped ContDiff

noncomputable section

namespace NavierStokes

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem Whitney.support_inside {s U : Set E} (hs : IsCompact s) (ho : IsOpen U)
    (hU : s ⊆ U) {f g : E → F} (hg : ContDiff ℝ ∞ g) (he : EqOn f g s) :
    ∃ G : E → F, ContDiff ℝ ∞ G ∧ HasCompactSupport G ∧ tsupport G ⊆ U ∧ EqOn f G s := by
  obtain ⟨χ,_,hχ,hc,ht,_,_,hV,h1⟩ := smooth_plateau hs ho hU
  refine ⟨χ • g,hχ.smul hg,hc.smul_right,(tsupport_smul_subset_left _ _).trans ht,?_⟩
  intro x hx
  rw [Pi.smul_apply',h1 x (hV hx),one_smul,he hx]

namespace Domain

variable {d : ℕ} (D : Domain d) [CompleteSpace F] {a b : ℝ}

theorem extend_cylinder {f : SpaceTime d → F}
    (hf : ContDiffOn ℝ ∞ f (Icc a b ×ˢ closure D.carrier)) :
    ∃ g : SpaceTime d → F, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧
      EqOn f g (Icc a b ×ˢ closure D.carrier) := by
  rcases lt_trichotomy a b with h|rfl|h
  · exact D.extend_cylinder_lt h hf
  · have hs : ContDiffOn ℝ ∞ (fun p : SpaceTime d => f (a,p.2))
        (Icc (a-1) (a+1) ×ˢ closure D.carrier) :=
      hf.comp (contDiffOn_const.prodMk contDiffOn_snd) (fun _ hp => ⟨⟨le_rfl,le_rfl⟩,hp.2⟩)
    obtain ⟨g,hg,hc,he⟩ := D.extend_cylinder_lt (by linarith : a-1 < a+1) hs
    refine ⟨g,hg,hc,?_⟩
    rintro ⟨t,x⟩ ⟨⟨ha,hb⟩,hx⟩
    change a ≤ t at ha
    change t ≤ a at hb
    obtain rfl := le_antisymm ha hb
    exact he ⟨⟨by dsimp;linarith,by dsimp;linarith⟩,hx⟩
  · exact ⟨0,contDiff_zero_fun,.zero,fun p hp => (h.not_ge (hp.1.1.trans hp.1.2)).elim⟩

theorem extend_closure_inside {f : Point d → F}
    (hf : ContDiffOn ℝ ∞ f (closure D.carrier)) {U : Set (Point d)} (ho : IsOpen U)
    (hU : closure D.carrier ⊆ U) :
    ∃ g : Point d → F, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧ tsupport g ⊆ U ∧
      EqOn f g (closure D.carrier) := by
  have hs : ContDiffOn ℝ ∞ (f ∘ Prod.snd) (Icc (0:ℝ) 1 ×ˢ closure D.carrier) :=
    hf.comp contDiffOn_snd fun _ h => h.2
  obtain ⟨g,hg,_,he⟩ := D.extend_cylinder_lt zero_lt_one hs
  exact Whitney.support_inside D.compact_closure ho hU
    (hg.comp (contDiff_const.prodMk contDiff_id) (g := g) (f := fun x => (0,x)))
      fun x hx => he (show ((0:ℝ),x) ∈ Icc 0 1 ×ˢ closure D.carrier from
        ⟨⟨le_rfl,zero_le_one⟩,hx⟩)

theorem extend_closure {f : Point d → F} (hf : ContDiffOn ℝ ∞ f (closure D.carrier)) :
    ∃ g : Point d → F, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧ EqOn f g (closure D.carrier) := by
  obtain ⟨g,hg,hc,_,he⟩ := D.extend_closure_inside hf isOpen_univ (subset_univ _)
  exact ⟨g,hg,hc,he⟩

theorem extend_cylinder_inside {f : SpaceTime d → F}
    (hf : ContDiffOn ℝ ∞ f (Icc a b ×ˢ closure D.carrier)) {U : Set (SpaceTime d)}
    (ho : IsOpen U) (hU : Icc a b ×ˢ closure D.carrier ⊆ U) :
    ∃ g : SpaceTime d → F, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧ tsupport g ⊆ U ∧
      EqOn f g (Icc a b ×ˢ closure D.carrier) := by
  obtain ⟨g,hg,_,he⟩ := D.extend_cylinder hf
  exact Whitney.support_inside (isCompact_Icc.prod D.compact_closure) ho hU hg he

end Domain
end NavierStokes
