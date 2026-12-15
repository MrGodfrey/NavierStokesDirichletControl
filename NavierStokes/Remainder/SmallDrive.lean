module

public import NavierStokes.Remainder.CorrectionSolution
public import NavierStokes.Remainder.Small
public import NavierStokes.Remainder.Bounded
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A physical small-error criterion for distributed controls

No bound on the derivatives of the force or on the unweighted gradient
of the reference field occurs in the uniform continuation constant. -/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ContDiff RealInnerProductSpace
noncomputable section

namespace NavierStokes.Remainder

open Domain Strong Linear

variable {d : ℕ} {D : Domain d} {G : Background d} {a b s t δ C H M : ℝ}
    {v : D.VGraph} {W : Point d → Point d} {hd : d = 2 ∨ d = 3}
    {N : D.VGraph →L[ℝ] D.Velocity →L[ℝ] D.Velocity}


open Pressure

set_option maxHeartbeats 650000 in
theorem small_drive [NeZero d]
    (hn : Relative (V := D.VGraph) (H := D.Velocity) D.massInclusion N)
    (ha : Advects D N) (M T : ℝ) :
    ∃ C : ℝ, 0 < C ∧
    ∀ {a b ε : ℝ} {U : ℝ → Point d → Point d} {p : ℝ → Point d → ℝ}
      {F L : NavierStokes.Force d} {x y : D.VGraph} (hf : Continuous F) (hr : Continuous L),
      a ≤ b → b-a ≤ T → 0 ≤ ε → C*ε < 1 →
      ContDiff ℝ ∞ (Function.uncurry U) → (∀ t ∈ Icc a b, ContDiff ℝ ∞ (p t)) →
      (∀ t ∈ Icc a b, ∀ z ∈ D.carrier, Piola.div (U t) z = 0) →
      (∀ t ∈ Icc a b, ∀ z ∈ frontier D.carrier, U t z = 0) →
      (∀ t ∈ Icc a b, ∀ z ∈ D.carrier, D.pointNS U p t z = F (t,z) + L (t,z)) →
      (∀ t ∈ Ioo a b, ∀ z ∈ D.carrier, ‖U t z‖ ≤ M) →
      (∀ t ∈ Ioo a b, ∀ z ∈ D.carrier, D.wallDist z * ‖fderiv ℝ (U t) z‖ ≤ M) →
      (∀ t ∈ Ioo a b, ‖bodySlice D hr t‖ ≤ ε) →
      (⇑(D.VEmbed x) =ᵐ[D.bulk] U a) → (⇑(D.VEmbed y) =ᵐ[D.bulk] U b) →
      ∃ u e l, Strong.Solution (V := D.VGraph) (H := D.Velocity) D.VEmbed N a b x
        (bodySlice D hf) u e l ∧ ‖u b - y‖ ≤ C*ε := by
  obtain ⟨H,hH,hh⟩ := D.hardy_exists
  obtain ⟨C,hC,h⟩ := small_existence (V := D.VGraph) (H := D.Velocity) (i := D.massInclusion)
    (N := N) D.massInclusion_compact D.massInclusion_injective hn (driftFactor H M) T
  refine ⟨C,hC,?_⟩
  intro a b ε U p F L x y hf hr hab hlen hε hsmall hU hp hdiv hw he hz hb hl hx hy
  let G : Background d := ⟨Function.uncurry U,hU⟩
  have hs : SmoothBalance D G p (bodySlice D hf + bodySlice D hr) a b :=
    smooth_balance hU hp hf hr hdiv he
  have hd (t) (ht : t ∈ Ioo a b) (v : D.VGraph) :
      ‖G.forward D t v‖ ≤ driftFactor H M * ‖v‖ := by
    have h₁ (z) (hm : z ∈ D.carrier) : 1 * ‖G.slice t z‖ ≤ M := (one_mul _).le.trans (hz t ht z hm)
    have h₂ (z) (hm : z ∈ D.carrier) :
        1 * D.wallDist z * ‖fderiv ℝ (G.slice t) z‖ ≤ M := by
      rw [one_mul]
      exact hb t ht z hm
    simpa only [one_mul] using forward_bound (hs.solenoidal t (Ioo_subset_Icc_self ht))
      zero_lt_one le_rfl hH hh h₁ h₂ v
  have hR := (bodySlice_memLp D hr a b).mono_measure
    (Measure.restrict_mono Ioo_subset_Icc_self le_rfl)
  obtain ⟨w,r,g,he',h'⟩ := h (B := G.forward D) (f := -bodySlice D hr)
    hε hsmall hab hlen (G.forward_smooth D).continuous.continuousOn hR.neg hd
    (fun t ht => by rw [Pi.neg_apply,norm_neg]; exact hl t ht)
  obtain ⟨u,e,l,hu,hb'⟩ := hs.correct (fun t ht z hm => hw t ht z hm) ha hab hx hy he'
  refine ⟨u,e,l,hu,?_⟩
  rw [hb',add_sub_cancel_left]
  exact h' b (right_mem_Icc.mpr hab)

end NavierStokes.Remainder
