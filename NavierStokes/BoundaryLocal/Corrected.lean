module

public import NavierStokes.BoundaryLocal.InitialGap
public import NavierStokes.BoundaryLocal.WallJet
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Existence of the strong correction with simultaneous size and tail estimates -/

@[expose] public section

open Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section

namespace NavierStokes.Linear.Boundary

open Domain Strong Pressure

variable {d : ℕ} [NeZero d] {D : Domain d} {Γ : Set (Point d)} (E : D.Enlargement Γ)
    {G : Background d} {a h σ R A B M : ℝ} {x : D.VGraph} {K : Set (Point d)}
    {F : NavierStokes.Force d} {w : ℝ → E.G.VGraph} {e : E.G.Path}

structure Corrected (G : Background d) (a h σ : ℝ) (x : D.VGraph) (w : ℝ → E.G.VGraph)
    (e : E.G.Path) (q : ℝ → D.VGraph) (s : D.Path) (U V T : ℝ) : Prop where
  solve : Solution D.massInclusion (G.forward D) a (a+h) x (correction a h σ (restricted E w)) q s
  large : FormBounds E.G.massInclusion a (a+h) w e U
  small : FormBounds D.massInclusion a (a+h) q s V
  tail : ∀ t ∈ Icc (a+7*h/8) (a+h), ‖D.massInclusion (q t)‖ ≤ T

def rampCost : ℝ := (cutoff_bound 1).choose

theorem rampCost_ge : 1 ≤ rampCost := (cutoff_bound 1).choose_spec.1

theorem derivative_bound (hσ : 0 < σ) (hs : σ ≤ h/12) (hh : h ≤ 1) (a t : ℝ) :
    ‖deriv (cutoff a h σ) t‖ ≤ rampCost*σ⁻¹ := by
  have hb := (cutoff_bound 1).choose_spec.2 hσ (by linarith) hs a t
  simpa only [pow_one,rampCost] using hb.derivative.base

def tailCost (A B M : ℝ) : ℝ :=
  (Real.sqrt (2:ℝ)*(strongCost B+strongCost A)+1) * Real.exp (M^2)

theorem corrected (H : SmoothControl E.G G K a h (E.extendV x) σ R F w e)
    (hx : ‖x‖ ≤ R) (hσ : 0 < σ) (hs : σ ≤ h/12) (hh : h ≤ 1)
    (hA : BoundedDrift (V := E.G.VGraph) (H := E.G.Velocity) (G.forward E.G) a (a+h) A)
    (hB : BoundedDrift (V := D.VGraph) (H := D.Velocity) (G.forward D) a (a+h) B)
    (hM : BoundedDrift (V := D.VGraph) (H := D.Velocity) (G.backward D) a (a+h) M) :
    ∃ q s, Corrected E G a h σ x w e q s (strongCost A * R)
      (strongCost B * (rampCost*σ⁻¹*R)) (tailCost A B M * R * Real.sqrt σ) := by
  have ho : a ≤ a+h := by linarith
  have hl : a+h-a ≤ 1 := by linarith
  have hR := (norm_nonneg _).trans hx
  have hK := zero_le_one.trans rampCost_ge
  have h₁ := form_bounds H.solve E.G.massInclusion_compact E.G.massInclusion_injective ho hl
    hA (by simpa using hx) ((bodySlice_memLp E.G H.smooth.continuous a (a+h)).mono_measure
      (Measure.restrict_mono Ioo_subset_Icc_self le_rfl)) H.load
  obtain ⟨v,r,hv⟩ := solve D.massInclusion_compact D.massInclusion_injective hB.continuous
    MemLp.zero ho x
  have h₂ := form_bounds hv D.massInclusion_compact D.massInclusion_injective ho hl
    hB hx MemLp.zero (by rw [MemLp.toLp_zero,norm_zero];exact hR)
  have hg : MemLp (correction a h σ (restricted E w)) 2 (timeMeasure a (a+h)) :=
    (Energy.Galerkin.continuous_memLp_two
      (correction_continuous (h := h) (σ := σ) (restricted_continuous E H))).mono_measure
      (Measure.restrict_mono Ioo_subset_Icc_self le_rfl)
  have hn : ‖hg.toLp _‖ ≤ rampCost*σ⁻¹*R := by
    refine time_norm_bound ho hl hg (by positivity) (fun t ht => ?_)
    rw [correction,norm_smul,norm_neg]
    exact mul_le_mul (derivative_bound hσ hs hh _ _)
      ((E.restrict_norm _).trans ((E.G.VEmbed_norm_le _).trans (H.form t ht)))
      (norm_nonneg _) (by positivity)
  obtain ⟨q,s,hq⟩ := solve D.massInclusion_compact D.massInclusion_injective hB.continuous hg ho x
  have hi : ‖x‖ ≤ rampCost*σ⁻¹*R := hx.trans (le_mul_of_one_le_left hR
    (one_le_mul_of_one_le_of_one_le rampCost_ge ((one_le_inv₀ hσ).mpr (by linarith))))
  refine ⟨q,s,hq,h₁,form_bounds hq D.massInclusion_compact D.massInclusion_injective ho hl hB hi hg hn,
    fun t ht => (restricted_tail E H hv hq hM.bound hσ hs hh h₁ h₂ t ht).trans ?_⟩
  unfold tailCost
  exact le_of_eq (by ring)

end NavierStokes.Linear.Boundary
