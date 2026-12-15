module

public import NavierStokes.Stress.RotationTrial
public import NavierStokes.Remainder.SlowStart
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

variable {F : Split B U} (S : B.Layer T a b (mixCorrection F) δ C κ)
    (P : UnitTorque D Q p)

theorem inactive_tail (F : Split B U) (hab : a < b) :
    ∃ s : ℝ, a ≤ s ∧ s < b ∧ ∀ t ∈ Ioo s b, Inactive F t := by
  obtain ⟨K,hK,hki,hi⟩ := inactive_time F
  obtain ⟨s,hs,hm⟩ := (hK.insert a).exists_isMaxOn (insert_nonempty a K) continuousOn_id
  refine ⟨s,hm (mem_insert _ _),?_,fun t ht => hi t fun h => ht.1.not_ge (hm (mem_insert_of_mem _ h))⟩
  rcases hs with rfl|h
  · exact hab
  · exact (hki h).2

theorem trial_ends (ht : t ∈ Icc a b) (ho : t ∉ Ioo a b) :
    EqOn (trial S P ε t) (U t) (closure D.carrier) := by
  obtain ⟨K,_,hki,hi⟩ := inactive_time F
  exact fun _ hx => trial_vanishes S P ht (hi t fun h => ho (hki h)) hx

theorem trial_tail (hε : ε^2 = δ) (hp : p ∈ tangentMotions D field) (h : B.Cancels p f)
    (hu : Regular U) {q : Scalar 3} (hq : ContDiff ℝ ∞ q.uncurry)
    (ht : t ∈ Ioo a b) (hi : ∀ᶠ s in 𝓝 t, Inactive F s)
    {x : Point 3} (hx : x ∈ D.carrier) (he : D.pointNS U q t x = assemble f t x) :
    D.pointNS (trial S P ε) (potential S ε q) t x = assemble (torqueFree S P ε f) t x := by
  have ht' := Ioo_subset_Icc_self ht
  have hz := hi.self_of_nhds
  have hv : ∀ᶠ s in 𝓝 t, EqOn (trial S P ε s) (base S ε s) (closure D.carrier) := by
    filter_upwards [hi,isOpen_Ioo.mem_nhds ht] with s hs hst
    intro y hy
    have ha := Ioo_subset_Icc_self hst
    rw [trial_vanishes S P ha hs hy]
    simp [base,Z_vanishes S ha hs hy]
  have hr : S.R t =ᶠ[𝓝 x] 0 := (eventually_mem_set.mpr (D.isOpen.mem_nhds hx)).mono fun y hy =>
    (S.vanishes t ht' hz.1 hz.2 y (subset_closure hy)).2
  have hu' : trial S P ε t =ᶠ[𝓝 x] base S ε t :=
    (eventually_mem_set.mpr (D.isOpen.mem_nhds hx)).mono fun _ hy => hv.self_of_nhds (subset_closure hy)
  have hd : (fun s => trial S P ε s x) =ᶠ[𝓝 t] (fun s => base S ε s x) :=
    hv.mono fun _ hy => hy (subset_closure hx)
  have hb : D.pointNS (trial S P ε) (potential S ε q) t x =
      D.pointNS (base S ε) (potential S ε q) t x := by
    rw [pointNS,pointNS,hd.deriv_eq,vectorLaplace_congr hv.self_of_nhds (subset_closure hx),
      hu'.fderiv_eq,hu'.self_of_nhds]
  have hm := B.average hp h t
  simp [B.weight_zero _ hz.1] at hm
  have hw : wallMoment D p (Z S t) = 0 := by
    rw [wallMoment,integral_eq_zero_of_ae,zero_div]
    filter_upwards [D.ae_boundary] with y hy
    simp [Z_vanishes S ht' hz (frontier_subset_closure hy)]
  rw [hb,base_identity S hε hu hq ht hx he,torqueFree_eq S P hp ht']
  simp [Osc.mixed,hr.fderiv_eq,hr.self_of_nhds,oscillation,
    show ∀ i, (mixCorrection F).F i t = 0 from hz.2,hm,hw]

theorem vectorResidual (D : Domain 3) (a b : ℝ) (hu : Regular U) {q : Scalar 3}
    (hq : ContDiff ℝ ∞ q.uncurry) (f : Fin 3 → Smooth (SpaceTime 3)) :
    ∃ R : Force 3, ContDiff ℝ ∞ R ∧
      ∀ t ∈ Icc a b, ∀ x ∈ D.carrier, D.pointNS U q t x = vectorForce f (t,x) + R (t,x) := by
  obtain ⟨Y,hY,_,he⟩ := D.extend_cylinder (a := a) (b := b)
    ((D.closedNS_joint (U := U) (p := q) (ContDiff.contDiffOn hu) hq.contDiffOn).mono
      (prod_mono (subset_univ _) (Subset.refl _)))
  refine ⟨Y - vectorForce f,hY.sub (vectorSmooth f),?_⟩
  intro t ht x hx
  rw [Pi.sub_apply,add_sub_cancel,← D.closedNS_eq U q t hx]
  exact @he (t,x) ⟨ht,subset_closure hx⟩

end
end NavierStokes.Stress.Rotation
