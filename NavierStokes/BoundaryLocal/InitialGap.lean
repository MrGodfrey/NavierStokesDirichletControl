module

public import NavierStokes.BoundaryLocal.FormBounds
public import NavierStokes.BoundaryLocal.Tail
public import NavierStokes.BoundaryLocal.Wall
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The small initial gap and final mass after restricting the expanded solution -/

@[expose] public section

open Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section

namespace NavierStokes.Linear.Boundary

open Domain Strong

variable {d : ℕ} [NeZero d] {D : Domain d} {Γ : Set (Point d)} (E : D.Enlargement Γ)
    {G : Background d} {a h σ R A B M : ℝ} {x : D.VGraph} {K : Set (Point d)}
    {F : NavierStokes.Force d} {w : ℝ → E.G.VGraph} {e : E.G.Path}
    {v q : ℝ → D.VGraph} {r s : D.Path}

def restricted (w : ℝ → E.G.VGraph) (t : ℝ) : D.Velocity :=
  E.restrict (E.G.massInclusion (w t))

theorem restricted_continuous (H : SmoothControl E.G G K a h (E.extendV x) σ R F w e) :
    ContinuousOn (restricted E w) (Icc a (a+h)) :=
  E.restrict.continuous.comp_continuousOn
    (E.G.massInclusion.continuous.comp_continuousOn H.solve.strong.continuous)

theorem initial_gap (H : SmoothControl E.G G K a h (E.extendV x) σ R F w e)
    (hv : Solution D.massInclusion (G.forward D) a (a+h) x 0 v r)
    (hσ : 0 < σ) (hs : σ ≤ h/12)
    (h₁ : FormBounds E.G.massInclusion a (a+h) w e A)
    (h₂ : FormBounds D.massInclusion a (a+h) v r B)
    (t : ℝ) (ht : t ∈ Icc (a+σ) (a+2*σ)) :
    ‖D.massInclusion (v t) - restricted E w t‖ ≤ Real.sqrt (2:ℝ) * (B+A) * Real.sqrt σ := by
  have ha : a ∈ Icc a (a+h) := left_mem_Icc.mpr (by linarith)
  have ht' : t ∈ Icc a (a+h) := ⟨by linarith [ht.1],by linarith [ht.2]⟩
  obtain ⟨he,he'⟩ := h₁.rate
  obtain ⟨hr,hr'⟩ := h₂.rate
  have hY := H.solve.holder_of_rate he le_rfl ha ht'
  have hV := hv.holder_of_rate hr le_rfl ha ht'
  rw [hv.strong.initial] at hV
  have hJ := (E.restrict_norm _).trans hY
  rw [map_sub,H.solve.strong.initial,
    show E.G.massInclusion (E.extendV x) = E.extend (D.massInclusion x) from rfl,
    E.restrict_extend] at hJ
  have hd : Real.sqrt |t-a| ≤ Real.sqrt (2:ℝ)*Real.sqrt σ := by
    rw [← Real.sqrt_mul (by norm_num)]
    exact Real.sqrt_le_sqrt (abs_le.mpr ⟨by linarith [ht.1],by linarith [ht.2]⟩)
  have hA := (norm_nonneg _).trans he'
  have hB := (norm_nonneg _).trans hr'
  have hi : ‖D.massInclusion x - restricted E w t‖ ≤ Real.sqrt (2:ℝ) * Real.sqrt σ * A := by
    rw [norm_sub_rev]
    exact hJ.trans (mul_le_mul hd he' (norm_nonneg _) (by positivity))
  refine (norm_sub_le_norm_sub_add_norm_sub _ (D.massInclusion x) _).trans
    ((add_le_add (hV.trans (mul_le_mul hd hr' (norm_nonneg _) (by positivity))) hi).trans ?_)
  exact le_of_eq (by ring)

theorem restricted_tail (H : SmoothControl E.G G K a h (E.extendV x) σ R F w e)
    (hv : Solution D.massInclusion (G.forward D) a (a+h) x 0 v r)
    (hq : Solution D.massInclusion (G.forward D) a (a+h) x
      (correction a h σ (restricted E w)) q s)
    (hB : ∀ t ∈ Icc a (a+h), ‖G.backward D t‖ ≤ M)
    (hσ : 0 < σ) (hs : σ ≤ h/12) (hh : h ≤ 1)
    (h₁ : FormBounds E.G.massInclusion a (a+h) w e A)
    (h₂ : FormBounds D.massInclusion a (a+h) v r B)
    (t : ℝ) (ht : t ∈ Icc (a+7*h/8) (a+h)) :
    ‖D.massInclusion (q t)‖ ≤
      (Real.sqrt (2:ℝ)*(B+A)+R) * Real.exp (M^2) * Real.sqrt σ := by
  have ha : a ∈ Icc a (a+h) := left_mem_Icc.mpr (by linarith)
  have hA := (norm_nonneg _).trans (h₁.form _ ha)
  have hB' := (norm_nonneg _).trans (h₂.form _ ha)
  have hR := (norm_nonneg _).trans (H.form _ ha)
  have he (s) (ht : s ∈ Icc (a+3*h/4) (a+7*h/8)) : ‖restricted E w s‖ ≤ R*Real.sqrt σ := by
    refine (E.restrict_norm _).trans ((H.last s ⟨ht.1,by linarith [ht.2]⟩).trans ?_)
    exact mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le (by nlinarith)) hR
  refine (tail hσ hs hh hv hq hB (restricted_continuous E H) (by positivity) (by positivity)
    (initial_gap E H hv hσ hs h₁ h₂) he t ht).trans ?_
  exact le_of_eq (by ring)

end NavierStokes.Linear.Boundary
