module

public import NavierStokes.Stress.RotationRapid
public import NavierStokes.Layers.ComplexResponse
public import NavierStokes.Remainder.RapidDrive
public import NavierStokes.Stress.RotationReach
import Mathlib.Tactic.Ring

@[expose] public section

namespace NavierStokes.Stress.Rotation

noncomputable section

open Set Smooth Filter Topology
open scoped ContDiff RealInnerProductSpace Distributions

open Domain Line

open External External.Rigid MeasureTheory BoxVolume

variable {D : Domain 3} {I K : Set ℝ} {Q : Set (Point 3)} {f : Fin 3 → Smooth (SpaceTime 3)}

open Layers Osc

variable {p : Point 3} {T : D.TubeWidth} {a b t δ C κ ε : ℝ}
    {B : Data D (Ioo a b) Q} {U : Field 3}

open Strong

variable {N : D.VGraph →L[ℝ] D.Velocity →L[ℝ] D.Velocity}

set_option maxHeartbeats 700000 in
theorem balanced_solution (hn : Relative (V := D.VGraph) (H := D.Velocity) D.VEmbed N)
    (ha : Advects D N) (hr : Realizes D (Or.inr rfl) N)
    (hab : a < b) (hQ : Q ⊆ D.carrier) (P : UnitTorque D Q p)
    (hp : p ∈ tangentMotions D field) (hg : ∀ q ∈ tangent D, ∃ c : ℝ, q = c • p)
    (h : B.Cancels p f) (hf : ∀ i, Inside (Ioo a b ×ˢ Q) (f i))
    (hu : Regular U) {q : Scalar 3} (hq : ContDiff ℝ ∞ q.uncurry)
    (hd : ∀ t ∈ Icc a b, ∀ x ∈ D.carrier, Piola.div (U t) x = 0)
    (hw : ∀ t ∈ Icc a b, EqOn (U t) 0 (frontier D.carrier))
    (he : ∀ t ∈ Ioo a b, ∀ x ∈ D.carrier, D.pointNS U q t x = assemble f t x)
    {x y : D.VGraph} (hx : ⇑(D.VEmbed x) =ᵐ[D.bulk] U a)
    (hy : ⇑(D.VEmbed y) =ᵐ[D.bulk] U b) {η : ℝ} (hη : 0 < η) :
    ∃ g : Fin 3 → Smooth (SpaceTime 3), (∀ i, Inside (Ioo a b ×ˢ Q) (g i)) ∧
      Balanced D g ∧ ∃ u r l, Solution (V := D.VGraph) (H := D.Velocity) D.VEmbed N a b x
        (Pressure.bodySlice D (vectorSmooth g).continuous) u r l ∧ ‖u b - y‖ < η := by
  obtain ⟨T⟩ := D.tubeWidth_exists
  obtain ⟨F⟩ := split_exists B hu hw
  obtain ⟨s,has,hsb,hi⟩ := inactive_tail F hab
  obtain ⟨C,κ,hC,hκ,hS⟩ := complex_response T hab tone sign (fun i => (B.W i).A)
    (fun i => freq_pos i.1) (fun i => (B.W i).smooth) (fun i => (B.W i).tangent)
    (mixCorrection F) (fun i => (F i).tangent)
  obtain ⟨M,hm⟩ := bounds F P T hu C κ
  obtain ⟨W,hW,hw'⟩ := hm.rapid hu hC hκ hQ hw
  obtain ⟨k,hk,hd'⟩ := Remainder.rapid_drive hn ha hr
  obtain ⟨ρ,hρ,hsol⟩ := hd' has hsb W hW η hη
  let ε := min ρ (min 1 (k/(C*(2/κ))))
  have hε : 0 < ε := by unfold ε;positivity
  have h₁ : ε ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have h₂ : C * (2/κ) * ε ≤ k :=
    (le_div_iff₀' (by positivity)).mp ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨S⟩ := hS (ε^2) (sq_pos_of_pos hε) (pow_le_one₀ hε.le h₁)
  let g := torqueFree S P ε f
  have hv := trial_regular S P ε hu
  have hq' := potential_smooth S ε hq
  obtain ⟨R,hR,he'⟩ := vectorResidual D a b hv hq' g
  obtain ⟨hfast,hslow⟩ := hw' ε hε h₁ S hR.continuous (by
    intro t ht z hz
    have heq := trial_identity S P rfl (sq_pos_of_pos hε) hp h hu hq ht hz (he t ht z hz)
    rw [he' t (Ioo_subset_Icc_self ht) z hz] at heq
    exact add_left_cancel heq)
  refine ⟨g,torqueFree_inside S P ε hf,P.balanced _ hg,?_⟩
  apply hsol (vectorSmooth g).continuous hR.continuous hε (min_le_left _ _) hv
    (fun t _ => scalar_slice hq' t) (fun t ht z hz => trial_div S P hu ht hz (hd t ht z hz))
    (fun t ht z hz => trial_wall S P hQ ht hz (hw t ht hz)) he' (hfast k h₂)
  · intro t ht z hz
    have ht' := Ioo_subset_Ioo has (le_refl b) ht
    refine ⟨?_,hslow t (Ioo_subset_Icc_self ht') (hi t ht) z hz⟩
    have hzero := trial_tail S P (ε := ε) rfl hp h hu hq ht'
      ((eventually_mem_set.mpr (isOpen_Ioo.mem_nhds ht)).mono hi) hz (he t ht' z hz)
    rw [he' t (Ioo_subset_Icc_self ht') z hz] at hzero
    exact add_left_cancel (hzero.trans (add_zero _).symm)
  · exact hx.trans ((ae_restrict_mem D.isOpen.measurableSet).mono fun z hz =>
      (trial_ends S P (left_mem_Icc.mpr hab.le) (by simp) (subset_closure hz)).symm)
  · exact hy.trans ((ae_restrict_mem D.isOpen.measurableSet).mono fun z hz =>
      (trial_ends S P (right_mem_Icc.mpr hab.le) (by simp) (subset_closure hz)).symm)


theorem spin_reduction (hn : Relative (V := D.VGraph) (H := D.Velocity) D.VEmbed N)
    (ha : Advects D N) (hr : Realizes D (Or.inr rfl) N) (hQ : D.IsInteriorControl Q) :
    SpinReduction D N Q := by
  by_cases ht : tangent D = ⊥
  · exact spin_trivial ht
  obtain ⟨p,⟨hp,hp'⟩,_⟩ := generator D ht
  have hg : ∀ q ∈ tangent D, ∃ c : ℝ, q = c • p.val :=
    fun q hq => ⟨rate D ⟨q,hq⟩,congrArg Subtype.val (hp' ⟨q,hq⟩)⟩
  have hp₁ : p.val 2 = 1 := hp
  obtain ⟨P⟩ := unitTorque hQ hp₁
  intro A η hη
  have hab := A.early.2.trans A.ordered
  have hf := components_inside A.smooth A.compact A.support
  obtain ⟨B,hB⟩ := data_exists isOpen_Ioo hQ p.property hp₁ hf
  obtain ⟨U,q,hu,hq,h⟩ := A.classical (Or.inr rfl) hn ha
  obtain ⟨g,hg',hb,u,r,l,hs,he⟩ := balanced_solution (U := U) hn ha hr hab hQ.2.2 P p.property hg
    hB hf hu hq (fun t ht z hz => ((h t ht).2.2 z hz).1)
    (fun t ht z hz => (h t ht).2.1 z hz)
    (fun t ht z hz => ((h t (Ioo_subset_Icc_self ht)).2.2 z hz).2)
    (h _ (left_mem_Icc.mpr hab.le)).1 (h _ (right_mem_Icc.mpr hab.le)).1 hη
  obtain ⟨A',_,hA',h₁⟩ := rebuild hn A hg' hs
  exact ⟨A',hA'.symm ▸ hb,by rwa [h₁]⟩

/-- Interior entry in three dimensions, including domains with a vertical rotation symmetry. -/
theorem vertical_interior (hQ : D.IsInteriorControl Q) (h : Drives D (Or.inr rfl))
    (hab : a < b) {v : D.Path} {z : D.Velocity} (hx : z ∈ D.V) (hv : v b ∈ D.V) :
    Iteration.InteriorEntry Q (axis 2) z v a b := by
  obtain ⟨N,hn,hr,ha⟩ := (stokesH2 D).physical_exists (Or.inr rfl)
  obtain ⟨l,r,hl,hB,hsub⟩ := inner_box hQ
  exact entry_of_reach hr hab (fun X Y _ hη =>
    (vertical_reach hn ha hl hB (h N hn hr ha _ hB) (spin_reduction hn ha hr hB)
      hab X Y hη).enlarge hsub) hx hv

end
end NavierStokes.Stress.Rotation
