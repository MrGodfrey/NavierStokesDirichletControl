module

public import NavierStokes.Stress.OscEnvelope
import Mathlib.Tactic.Ring

@[expose] public section

namespace NavierStokes.Stress.Osc

noncomputable section

open Set Smooth Filter Topology
open scoped ContDiff RealInnerProductSpace Distributions

open Domain Line

variable {d : ℕ} {D : Domain d} {I : Set ℝ} {Q : Set (Point d)} {j : Fin d}

open Layers

variable {ι : Type} [Fintype ι] {a b δ C κ : ℝ} {W : ι → Wave D (Ioo a b) Q j}
    {U : Field d} {n : ι → ℕ} {P : Projections W U}

def singleForce (j : Fin d) (g : Smooth (SpaceTime d)) : Force d :=
  fun z => ev z g • axis j

theorem singleForce_smooth (j : Fin d) (g : Smooth (SpaceTime d)) :
    ContDiff ℝ ∞ (singleForce j g) :=
  (regular g).smul contDiff_const

theorem singleForce_support (j : Fin d) (g : Smooth (SpaceTime d)) :
    tsupport (singleForce j g) ⊆ tsupport g.val := by
  apply closure_mono
  intro z hz
  exact fun he => hz (by change g.val z • axis j = 0;rw [he,zero_smul])

/-- The uniform constant in the drift bounds is fixed before the desired error. -/
structure Trial (D : Domain d) (a b : ℝ) (Q : Set (Point d)) (j : Fin d) (U : Field d)
    (M ε : ℝ) where
  V : Field d
  p : Scalar d
  g : Smooth (SpaceTime d)
  R : Force d
  smooth : ContDiff ℝ ∞ (Function.uncurry V)
  pressure : ContDiff ℝ ∞ (Function.uncurry p)
  inside : Inside (Ioo a b ×ˢ Q) g
  error : ContDiff ℝ ∞ R
  div : ∀ t ∈ Icc a b, ∀ x ∈ D.carrier, Piola.div (V t) x = 0
  wall : ∀ t ∈ Icc a b, ∀ x ∈ frontier D.carrier, V t x = 0
  ends : ∀ t ∈ Icc a b, t ∉ Ioo a b → EqOn (V t) (U t) (closure D.carrier)
  eqn : ∀ t ∈ Icc a b, ∀ x ∈ D.carrier, D.pointNS V p t x = singleForce j g (t,x) + R (t,x)
  bound : ∀ t ∈ Ioo a b, ∀ x ∈ D.carrier,
    ‖V t x‖ + D.wallDist x * ‖fderiv ℝ (V t) x‖ ≤ M
  small : ∀ t ∈ Ioo a b, ‖Pressure.bodySlice D error.continuous t‖ ≤ ε

theorem residual [NeZero d] (hu : Regular U) {p : Scalar d}
    (hp : ContDiff ℝ ∞ (Function.uncurry p)) (j : Fin d) (g : Smooth (SpaceTime d)) :
    ∃ R : Force d, ContDiff ℝ ∞ R ∧
      ∀ t ∈ Icc a b, ∀ x ∈ D.carrier, D.pointNS U p t x = singleForce j g (t,x) + R (t,x) := by
  obtain ⟨F,hF,_,he⟩ := D.extend_cylinder (a := a) (b := b)
    ((D.closedNS_joint (U := U) (p := p) (ContDiff.contDiffOn hu) hp.contDiffOn).mono
      (prod_mono (subset_univ _) (Subset.refl _)))
  refine ⟨F - singleForce j g,hF.sub (singleForce_smooth _ _),?_⟩
  intro t ht x hx
  rw [Pi.sub_apply,add_sub_cancel,← D.closedNS_eq U p t hx]
  exact @he (t,x) ⟨ht,subset_closure hx⟩


set_option maxHeartbeats 600000 in
theorem trials [NeZero d] (hn : ∀ i, 0 < n i) (hi : Function.Injective n)
    (hu : Regular U) {p : Scalar d} (hp : ContDiff ℝ ∞ (Function.uncurry p))
    (hd : ∀ t ∈ Icc a b, ∀ x ∈ D.carrier, Piola.div (U t) x = 0)
    (hw : ∀ t ∈ Icc a b, EqOn (U t) 0 (frontier D.carrier))
    {f : Fin d → Smooth (SpaceTime d)} (hf : ∀ i, Inside (Ioo a b ×ˢ Q) (f i))
    (he : ∀ t ∈ Ioo a b, ∀ x ∈ D.carrier, D.pointNS U p t x = assemble f t x)
    {pc : Smooth (SpaceTime d)} (hc : Inside (Ioo a b ×ˢ Q) pc)
    (hz : ∀ i, i ≠ j → corrected f W pc i = 0)
    (hC : 0 < C) (hκ : 0 < κ)
    (hS : ∀ δ : ℝ, 0 < δ → δ ≤ 1 → Nonempty (Response n P δ C κ)) :
    ∃ M : ℝ, ∀ ε : ℝ, 0 < ε → Nonempty (Trial D a b Q j U M ε) := by
  obtain ⟨M,hm⟩ := budget n P hu C
  obtain ⟨B,hB⟩ := D.compact_closure.exists_bound_of_continuousOn D.continuous_wallDist.continuousOn
  refine ⟨(M+M) + B*(M+M) + C,?_⟩
  intro ε hε
  have hm₀ := hm.nonneg
  obtain ⟨δ,hδ,h₁,hs⟩ := small_scale D hκ (A := M + 3*M*M)
    (B := C + (M+M)*C + C*(1+(M+M))) (by positivity) (by positivity) hε
  obtain ⟨S⟩ := hS δ hδ h₁
  have ha := approx_regular S hu
  have hb := pressure_regular S p pc hp
  obtain ⟨R,hR,hr⟩ := residual (D := D) (a := a) (b := b) ha hb j (scalarBody n W δ f pc)
  refine ⟨⟨approx S,pressure S p pc,scalarBody n W δ f pc,R,ha,hb,scalarBody_inside hf hc _ _ _,hR,
    fun t ht x hx => approx_div S hu ht hx (hd t ht x hx),
    fun t ht x hx => approx_wall S ht hx (hw t ht hx),
    fun _ ht ho => approx_ends S ht ho,hr,?_,?_⟩⟩
  · intro t ht x hx
    exact hm.weighted S hu hδ h₁ (Ioo_subset_Icc_self ht) hx hC hκ
      ((le_abs_self _).trans (hB x (subset_closure hx)))
  intro t ht
  have ht' := Ioo_subset_Icc_self ht
  apply hs hR.continuous t
  intro x hx
  have h := expansion S p pc hn hi hu hp hδ ht hx (he _ ht _ hx)
  rw [hr _ ht' _ hx,body_eq _ _ _ _ _ hz] at h
  have h' : R (t,x) = outerError S t x + collarError S t x := add_left_cancel h
  rw [h']
  exact (norm_add_le _ _).trans (add_le_add (hm.outer_bound S hu hδ h₁ ht' (subset_closure hx))
    (hm.collar_bound S hu hδ h₁ ht' hx (hw t ht')))

end
end NavierStokes.Stress.Osc
