module

public import NavierStokes.Remainder.Evolution
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The exact sum of a strong reference and its nonlinear correction -/

@[expose] public section

open Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology
noncomputable section

namespace NavierStokes.Remainder

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {i : V →L[ℝ] H} {a b s t δ C T : ℝ} {x : V} {B : ℝ → V →L[ℝ] H}
    {N : V →L[ℝ] H →L[ℝ] H} {w : ℝ → V} {d g f : ℝ → H}
    {P : ℝ → H →L[ℝ] H}


variable {z : ℝ → V} {p q R : ℝ → H}

theorem Evolution.combine (h : Strong.Solution i N a b x (f+R) z p q)
    (hw : Evolution i N B a b 0 (-R) w d g)
    (hl : ∀ᵐ t ∂timeMeasure a b,
      B t (w t) = i (w t) - N (z t) (g t) - N (w t) (q t)) :
    Strong.Solution i N a b x f (z+w) (p+d) (q+g) := by
  refine ⟨by rw [Pi.add_apply,h.initial,hw.initial,add_zero],
    h.continuous.add hw.continuous,h.rate.add hw.rate,h.elliptic.add hw.elliptic,
    fun t ht => ?_,?_,?_⟩
  · have hi : ∀ {u : ℝ → H}, MemLp u 2 (timeMeasure a b) → IntegrableOn u (Ioc a t) := by
      intro u hu
      rw [integrableOn_Ioc_iff_integrableOn_Ioo]
      exact ((hu.mono_measure (timeMeasure_mono (le_refl a) ht.2)).integrable (by norm_num))
    rw [Pi.add_apply,map_add,h.primitive t ht,hw.primitive t ht,map_zero,zero_add]
    simp only [Pi.add_apply]
    rw [
      integral_add (hi h.rate) (hi hw.rate),add_assoc]
  · filter_upwards [h.adjoint,hw.adjoint] with t hp hg
    rw [Pi.add_apply,map_add,hp,hg,Pi.add_apply]
  filter_upwards [h.equation,hw.equation,hl] with t hp hg hb
  simp only [Pi.add_apply,Pi.neg_apply,hb] at hp hg ⊢
  rw [show p t + d t + (q t + g t) = (p t + q t) + (d t + g t) by abel,hp,hg,
    map_add i,map_add N]
  simp only [add_apply,map_add]
  abel

end NavierStokes.Remainder
