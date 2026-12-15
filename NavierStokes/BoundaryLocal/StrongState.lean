module

public import NavierStokes.BoundaryLocal.TimeBound
public import NavierStokes.BoundaryLocal.Corrected
public import NavierStokes.Pressure.LiftGraph
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # The strong class for trajectories with general wall values -/

@[expose] public section

open Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section

namespace NavierStokes.Linear.Boundary

open Domain Strong

variable {d : ℕ} {D : Domain d} {a b R S : ℝ} {u v : ℝ → D.gradientGraph (Point d)}
    {e r : D.Path}

structure StrongState (D : Domain d) (a b : ℝ) (u : ℝ → D.gradientGraph (Point d))
    (e : D.Path) (R : ℝ) : Prop where
  continuous : ContinuousOn u (Icc a b)
  h1 : ∀ t ∈ Icc a b, ‖u t‖ ≤ R
  ac : AbsolutelyContinuousOnInterval (D.H1Embed ∘ u) a b
  derivative : ∀ᵐ t ∂timeMeasure a b, HasDerivAt (D.H1Embed ∘ u) (e t) t
  rate : TimeBound a b e R
  h2 : ∃ U : ℝ → D.vectorSobolev 2, TimeBound a b U R ∧
    ∀ᵐ t ∂timeMeasure a b, D.vectorSobolevEmbed 2 (U t) = D.H1Embed (u t)

namespace StrongState

theorem mono (h : StrongState D a b u e R) (hle : R ≤ S) : StrongState D a b u e S := by
  obtain ⟨U,hU,he⟩ := h.h2
  exact ⟨h.continuous,fun t ht => (h.h1 _ ht).trans hle,h.ac,h.derivative,
    h.rate.mono hle,U,hU.mono hle,he⟩

theorem add (h : StrongState D a b u e R) (k : StrongState D a b v r S) :
    StrongState D a b (u+v) (e+r) (R+S) := by
  obtain ⟨U,hU,he⟩ := h.h2
  obtain ⟨V,hV,hf⟩ := k.h2
  have heq : D.H1Embed ∘ (u+v) = D.H1Embed ∘ u + D.H1Embed ∘ v := by ext1;simp
  refine ⟨h.continuous.add k.continuous,fun t ht => (norm_add_le _ _).trans
    (add_le_add (h.h1 _ ht) (k.h1 _ ht)),heq.symm ▸ h.ac.add k.ac,?_,
    h.rate.add k.rate,U+V,hU.add hV,?_⟩
  · rw [heq]
    filter_upwards [h.derivative,k.derivative] with t ht hs using ht.add hs
  filter_upwards [he,hf] with t ht hs
  rw [Pi.add_apply,Pi.add_apply,map_add,map_add,ht,hs]

set_option maxHeartbeats 600000 in
theorem restrict [NeZero d] {Γ : Set (Point d)} (E : D.Enlargement Γ)
    {u : ℝ → E.G.gradientGraph (Point d)} {e : E.G.Path} (h : StrongState E.G a b u e R) :
    StrongState D a b (E.restrictH1 ∘ u) (E.restrict ∘ e) R := by
  obtain ⟨U,hU,he⟩ := h.h2
  let L : E.G.Velocity →L[ℝ] D.Velocity := E.restrict
  let A : E.G.gradientGraph (Point d) →L[ℝ] D.gradientGraph (Point d) := E.restrictH1
  refine ⟨A.continuous.comp_continuousOn h.continuous,
    fun t ht => (E.restrictH1_norm _).trans (h.h1 _ ht),
    L.lipschitzWith.comp_absolutelyContinuousOnInterval h.ac,?_,
    h.rate.dominated (L.continuous.comp_aestronglyMeasurable
      h.rate.mem.aestronglyMeasurable) (ae_of_all _ fun _ => E.restrict_norm _),
    E.restrictVector 2 ∘ U,hU.dominated ((E.restrictVector 2).continuous.comp_aestronglyMeasurable
      hU.mem.aestronglyMeasurable) (ae_of_all _ fun _ => E.restrictVector_norm _ _),?_⟩
  · filter_upwards [h.derivative] with t ht
    exact L.hasFDerivAt.comp_hasDerivAt _ ht
  filter_upwards [he] with t ht
  rw [Function.comp_apply,E.restrictVector_apply,ht]
  rfl

variable [NeZero d]

theorem of_form {w : ℝ → D.VGraph} {B : ℝ → HilbertMap D.VGraph D.Velocity}
    {x : D.VGraph} {f : D.Path} (h : Solution D.massInclusion B a b x f w e)
    (hab : a ≤ b) (hw : FormBounds D.massInclusion a b w e R) :
    StrongState D a b (D.toH1Graph ∘ w) e ((1+‖shiftedH2 D‖)*R) := by
  have hr := (norm_nonneg _).trans (hw.form a (left_mem_Icc.mpr hab))
  have hm := le_mul_of_one_le_left hr (le_add_of_nonneg_right (norm_nonneg (shiftedH2 D))
    : 1 ≤ 1+‖shiftedH2 D‖)
  obtain ⟨U,hU,he⟩ := hw.h2 D
  refine ⟨D.toH1Graph.continuous.comp_continuousOn h.strong.continuous,
    fun t ht => (hw.form t ht).trans hm,h.strong.ac hab,h.strong.derivative hab,
    TimeBound.mono hw.rate hm,U,hU.mono ?_,he⟩
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hr

end StrongState

end NavierStokes.Linear.Boundary
