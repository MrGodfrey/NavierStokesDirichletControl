module

public import NavierStokes.Control.VectorArc
public import NavierStokes.Control.VectorExtension
public import NavierStokes.Remainder.SlowRegular

/-!
# Ambient smooth representatives for the prescribed-time vector control

The actual solution, extended freely past its terminal time, is smooth on
each later closed subinterval. The ambient witnesses solve the equations
inside the domain and preserve the Dirichlet wall pointwise.
-/

@[expose] public section

open Set MeasureTheory Filter
open scoped ContDiff RealInnerProductSpace Topology

noncomputable section

namespace NavierStokes.Domain.VectorArc

open Pressure

variable {d : ℕ} {D : Domain d} {N : D.VGraph →L[ℝ] D.Velocity →L[ℝ] D.Velocity}
    {Q : Set (Point d)} {a b T : ℝ} {x y z : D.VGraph}

variable [NeZero d] {τ r : ℝ}

theorem classical_from (A : D.VectorArc N Q a τ b x) (hd : d = 2 ∨ d = 3)
    (hn : Strong.Relative (V := D.VGraph) (H := D.Velocity) D.VEmbed N)
    (ha : Strong.Advects D N) (hr : a < r) :
    ∃ U : ℝ → Point d → Point d, ∃ p : ℝ → Point d → ℝ,
      ContDiff ℝ ∞ (Function.uncurry U) ∧ ContDiff ℝ ∞ (Function.uncurry p) ∧
      ∀ t ∈ Icc r b, ⇑(D.VEmbed (A.w t)) =ᵐ[D.bulk] U t ∧
        (∀ x ∈ frontier D.carrier, U t x = 0) ∧
        ∀ x ∈ D.carrier, Piola.div (U t) x = 0 ∧ D.pointNS U p t x = A.F (t,x) := by
  obtain ⟨l,h⟩ := A.strong.body_load (hF := A.smooth) hn ha
  obtain ⟨hu,hl⟩ := h.orders (hF := A.smooth) hd
  let V := Function.curry (Strong.field (D.massInclusion ∘ A.w))
  let P := Function.curry (Strong.pressureField D l)
  obtain ⟨U,p,hU,hp,_,_,he⟩ := extend_pair (U := V) (p := P)
    (Strong.field_smooth isOpen_Ioo hu) (Strong.pressureField_smooth isOpen_Ioo hl) hr A.late
  refine ⟨U,p,hU,hp,fun t ht => ?_⟩
  have ht' : t ∈ Ioo a A.stop := ⟨hr.trans_le ht.1,ht.2.trans_lt A.late⟩
  obtain ⟨hV,_,hc⟩ := he t ht
  refine ⟨?_,?_,?_⟩
  · filter_upwards [Strong.field_ae hu ht',ae_restrict_mem D.isOpen.measurableSet] with y hy hm
    exact hy.symm.trans (hV (subset_closure hm))
  · intro y hy
    rw [← hV (frontier_subset_closure hy)]
    exact Strong.field_boundary_zero hu ht' (D.VEmbed_mem (A.w t)) hy
  · intro y hy
    rw [← (hc y hy).1,← (hc y hy).2]
    refine ⟨Remainder.field_solenoidal hu ht' hy,?_⟩
    have hz := h.pointwise (hF := A.smooth) hu hl ht' hy
    simpa [show (Strong.still d).slice t = (fun _ => 0) from rfl] using hz

theorem classical (A : D.VectorArc N Q a τ b x) (hd : d = 2 ∨ d = 3)
    (hn : Strong.Relative (V := D.VGraph) (H := D.Velocity) D.VEmbed N)
    (ha : Strong.Advects D N) :
    ∃ U : ℝ → Point d → Point d, ∃ p : ℝ → Point d → ℝ,
      ContDiff ℝ ∞ (Function.uncurry U) ∧ ContDiff ℝ ∞ (Function.uncurry p) ∧
      ∀ t ∈ Icc A.start b, ⇑(D.VEmbed (A.w t)) =ᵐ[D.bulk] U t ∧
        (∀ x ∈ frontier D.carrier, U t x = 0) ∧
        ∀ x ∈ D.carrier, Piola.div (U t) x = 0 ∧ D.pointNS U p t x = A.F (t,x) :=
  A.classical_from hd hn ha A.early.1

end NavierStokes.Domain.VectorArc
