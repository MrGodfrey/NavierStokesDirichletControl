module

public import NavierStokes.BoundaryLocal.CutState
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Strong-state bound for the exact sum of the lifting and the correction -/

@[expose] public section

open Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section

namespace NavierStokes.Linear.Boundary

open Domain Strong

variable {d : ℕ} [NeZero d] {D : Domain d} {Γ : Set (Point d)} (E : D.Enlargement Γ)
    {G : Background d} {a h σ R A B T : ℝ} {x : D.VGraph} {K : Set (Point d)}
    {F : NavierStokes.Force d} {w : ℝ → E.G.VGraph} {e : E.G.Path}
    {q : ℝ → D.VGraph} {s : D.Path}

def total (a h σ : ℝ) (w : ℝ → E.G.VGraph) (q : ℝ → D.VGraph) :
    ℝ → D.gradientGraph (Point d) :=
  cutoff a h σ • (E.restrictH1 ∘ E.G.toH1Graph ∘ w) + D.toH1Graph ∘ q

def totalRate (a h σ : ℝ) (w : ℝ → E.G.VGraph) (e : E.G.Path) (s : D.Path) : D.Path :=
  cutRate a h σ (restricted E w) (E.restrict ∘ e) + s

def stateCost (A B : ℝ) : ℝ :=
  (rampCost+1)*(1+‖shiftedH2 E.G‖)*strongCost A +
    (1+‖shiftedH2 D‖)*strongCost B*rampCost

theorem total_value (a h σ : ℝ) (w : ℝ → E.G.VGraph) (q : ℝ → D.VGraph) (t : ℝ) :
    D.H1Embed (total E a h σ w q t) =
      cutoff a h σ t • restricted E w t + D.massInclusion (q t) := by
  rw [total,Pi.add_apply,Pi.smul_apply',map_add,map_smul]
  rfl

theorem total_strong (H : SmoothControl E.G G K a h (E.extendV x) σ R F w e)
    (Hq : Corrected E G a h σ x w e q s (strongCost A * R)
      (strongCost B * (rampCost*σ⁻¹*R)) T)
    (hσ : 0 < σ) (hs : σ ≤ h/12) (hh : h ≤ 1) :
    StrongState D a (a+h) (total E a h σ w q) (totalRate E a h σ w e s)
      (stateCost E A B * σ⁻¹ * R) := by
  have ho : a ≤ a+h := by linarith
  have hu := ((StrongState.of_form H.solve ho Hq.large).restrict E).cut hσ hs hh
  have hv := StrongState.of_form Hq.solve ho Hq.small
  refine (hu.add hv).mono ?_
  let U := (1+‖shiftedH2 E.G‖) * (strongCost A * R)
  have hU : 0 ≤ U := mul_nonneg (by positivity)
    ((norm_nonneg _).trans (Hq.large.form a (left_mem_Icc.mpr ho)))
  have he := le_mul_of_one_le_left hU ((one_le_inv₀ hσ).mpr (by linarith))
  unfold stateCost
  unfold U at he
  linarith only [he]

theorem total_initial (hσ : 0 < σ) (hs : σ ≤ h/12)
    (hq : q a = x) : total E a h σ w q a = D.toH1Graph x := by
  have hn : a ∉ tsupport (cutoff a h σ) := fun ht => by
    have := (cutoff_support hσ hs ht).1
    linarith
  rw [total,Pi.add_apply,Pi.smul_apply',image_eq_zero_of_notMem_tsupport hn,zero_smul,
    zero_add,Function.comp_apply,hq]

theorem total_tail (hσ : 0 < σ) (hs : σ ≤ h/12) {t : ℝ} (ht : a+7*h/8 ≤ t) :
    total E a h σ w q t = D.toH1Graph (q t) := by
  have hz : cutoff a h σ t = 0 := by
    rw [cutoff,Pi.sub_apply,ramp_right hσ (by linarith),
      ramp_right (by linarith : 0 < h/8) (by linarith),sub_self]
  rw [total,Pi.add_apply,Pi.smul_apply',hz,zero_smul,zero_add,Function.comp_apply]

end NavierStokes.Linear.Boundary
