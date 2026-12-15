module

public import NavierStokes.Remainder.Fast
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Absorb the convection correction below a fixed mass threshold -/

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


def massGrowth (C : ℝ) := 8 * (2*C^2 + 4*C)^2 + 8*C + 7*C^2

theorem massGrowth_nonneg (h : 0 ≤ C) : 0 ≤ massGrowth C := by unfold massGrowth; positivity

private theorem scalar_rate {U W E D : ℝ} (hC : 0 ≤ C) (hδ : δ ≤ 1)
    (he : U^2/4 ≤ E) (hu : 2*C^2*U ≤ 1/8)
    (hd : D ≤ C*δ*W + C*U^2 - 7*W^2/8
      + (2*C^2*δ*U + (2*C^2+2*C)*W*U + 2*C^2*U*W^2)
      + (2*C*W*U + δ*C*U^2)) :
    D ≤ massGrowth C * (E + δ^2) - W^2/2 := by
  have he' : 0 ≤ E := (by positivity : 0 ≤ U^2/4).trans he
  have hx := mul_le_mul_of_nonneg_right hu (sq_nonneg W)
  have ht := mul_le_mul_of_nonneg_right hδ (show 0 ≤ C*U^2 by positivity)
  have hp := mul_le_mul_of_nonneg_right he
    (show 0 ≤ 8 * (2*C^2 + 4*C)^2 + 8*C + 4*C^2 by positivity)
  have hf := sq_nonneg (W - 4*C*δ)
  have hg := sq_nonneg (W - 4*(2*C^2+4*C)*U)
  have hk := sq_nonneg (C*(δ-U))
  unfold massGrowth
  linarith only [hd,hx,ht,hp,hf,hg,hk,show 0 ≤ 3*C^2*E by positivity,
    show 0 ≤ (8*(2*C^2+4*C)^2 + 8*C + 4*C^2)*δ^2 by positivity]

theorem FastBounds.energy_below (h : FastBounds i B f P a b δ C)
    (hδ : 0 < δ) (hc : δ*C ≤ 1/4) (w : ℝ → V) (ht : t ∈ Icc a b) :
    ‖i (w t)‖^2/4 ≤ corrected i δ P w t := by
  exact (corrected_bounds i hδ ((mul_le_mul_of_nonneg_left
    (h.size t ht) hδ.le).trans hc)).1

theorem FastBounds.energy_rate (h : FastBounds i B f P a b δ C)
    (hn : Conservative i N C) (hC : 0 ≤ C) (hδ : 0 < δ) (h1 : δ ≤ 1) (hc : δ*C ≤ 1/4)
    (ht : t ∈ Ioo a b) {p q : H} (hq : ContinuousLinearMap.adjoint i q = w t)
    (he : p + q = f t + B t (w t) - N (w t) q)
    (hp : HasDerivAt (i ∘ w) p t) (hu : 2*C^2*‖i (w t)‖ ≤ 1/8) :
    deriv (corrected i δ P w) t ≤ massGrowth C * (corrected i δ P w t + δ^2) - ‖w t‖^2/2 := by
  obtain ⟨hs,R,A,hR,hA,hp',ha⟩ := h.strain t ht
  have ht' := Ioo_subset_Icc_self ht
  have hb := h.size _ ht'
  obtain ⟨z,hi,hz,hd⟩ := corrected_rate i hδ hp hp' hs
  have htest := hn.test (z := z) h hC hδ ht hq he (hi.trans (by gcongr)) (hz.trans (by gcongr))
  have hm := hn.bulk h ht hq he (ha _)
  have hr := (le_abs_self _).trans hd
  rw [inner_add_right] at hr
  have herror : 2*‖A‖*‖w t‖*‖i (w t)‖ + δ*‖R‖*‖i (w t)‖^2 ≤
      2*C*‖w t‖*‖i (w t)‖ + δ*C*‖i (w t)‖^2 := by gcongr
  apply scalar_rate hC h1 (h.energy_below hδ hc w ht') hu
  linarith only [htest,hm,hr,herror]

end NavierStokes.Remainder
