module

public import NavierStokes.Harmonic.ExteriorIdentity
public import NavierStokes.Harmonic.RepairTone
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Bounds for the slow correction and the mixed repair

First subtract the leading harmonic repair before differentiating.
The remaining mixed force is quadratic in the layer thickness. -/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ContDiff RealInnerProductSpace
noncomputable section

namespace NavierStokes.Harmonic

open Domain Linear Linear.Smoothing Stress Stress.Line Stress.Osc Pressure Real
attribute [local instance] Linear.Smoothing.compactCarrier

open Three

variable {D : Domain 3} {Q : Set (Point 3)} {ι J : Type} {T : D.TubeWidth}
    {G : Background 3} {a b s t h τ B C K κ δ m : ℝ} {M : Exterior D Q ι}
    {j : ι × Bool} {α : ι → Smooth ℝ} {X : Osc.Field 3}

variable (P : EdgeCancel M j G s t) (T : D.TubeWidth)

theorem compact_norm_bound (D : Domain 3) (s t : ℝ) (h : Regular X) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ τ ∈ Icc s t, ∀ x ∈ D.carrier, ‖X τ x‖ ≤ L := by
  obtain ⟨K,hK⟩ := ((isCompact_Icc (a := s) (b := t)).prod D.compact_closure
    ).exists_bound_of_continuousOn (show ContDiff ℝ ∞ X.uncurry from h).continuous.continuousOn
  exact ⟨|K|,abs_nonneg _,fun τ hτ x hx =>
    (hK (τ,x) ⟨hτ,subset_closure hx⟩).trans (le_abs_self _)⟩

theorem wave_bound :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ {δ B : ℝ}, 0 ≤ B → ∀ (α : ι → Smooth ℝ),
      (∀ τ, JetBound 3 (α j.1).val τ B) →
      ∀ τ ∈ Icc s t, ∀ x ∈ D.carrier, ‖waveRemainder P δ α τ x‖ ≤ L*B*δ^2 := by
  obtain ⟨U,hU,hu⟩ := compact_norm_bound D s t P.smooth
  obtain ⟨V,hV,hv⟩ := compact_norm_bound D s t (X := linearForce G P.V) (linearForce_smooth G P.smooth)
  obtain ⟨W,hW,hw⟩ := P.trig.bounded
  refine ⟨W*U + W*V,by positivity,?_⟩
  intro δ B hB α ha τ ht x hx
  rw [waveRemainder,Pi.add_apply]
  apply (norm_add_le _ _).trans
  simp only [Pi.smul_apply,fast_eq,P.eval,angle,norm_smul,Real.norm_of_nonneg (sq_nonneg _)]
  have h₁ := mul_le_mul (ha τ).derivative.base
    (mul_le_mul_of_nonneg_left (mul_le_mul (hw (τ/δ^2)) (hu τ ht x hx)
      (norm_nonneg _) hW) (sq_nonneg δ)) (by positivity) hB
  have h₂ := mul_le_mul (ha τ).base
    (mul_le_mul_of_nonneg_left (mul_le_mul (hw (τ/δ^2)) (hv τ ht x hx)
      (norm_nonneg _) hW) (sq_nonneg δ)) (by positivity) hB
  exact (add_le_add h₁ h₂).trans_eq (by ring)

def repairFactor (M : Exterior D Q ι) (j : ι × Bool) :=
  -Exterior.unit j.2 / Layers.root (M.n j.1)

def repairMix (G : Background 3) (V : Point 3 → Point 3) :=
  Osc.mixed G.slice (fun _ => V)

theorem repairMix_smooth (G : Background 3) {V : Point 3 → Point 3} (hv : ContDiff ℝ ∞ V) :
    Regular (repairMix G V) :=
  (show Regular G.slice from G.smooth).mixed (hv.comp contDiff_snd)

variable {V : Point 3 → Point 3}

def Fits (M : Exterior D Q ι) (T : D.TubeWidth) (j : ι × Bool) (V : Point 3 → Point 3) :=
  ∀ θ : ℝ, EqOn (M.correction T j θ)
    (Layers.wave (M.n j.1) (repairFactor M j) θ • V) (closure D.carrier)

def repairAmp (M : Exterior D Q ι) (j : ι × Bool) (δ τ : ℝ) :=
  δ * Layers.wave (M.n j.1) (repairFactor M j) (τ/δ^2)

theorem repair_diff (hv : ContDiff ℝ ∞ V) (he : Fits M T j V)
    (R : M.oneResponse T s t j P.modes δ C κ) (hr : R.LeadingC1)
    (ht : τ ∈ Icc s t) {x : Point 3} (hx : x ∈ D.carrier)
    (hg : ‖G.slice τ x‖ + ‖fderiv ℝ (G.slice τ) x‖ ≤ K) :
    ‖Osc.mixed G.slice R.R τ x - repairAmp M j δ τ • repairMix G V τ x‖ ≤ K*(C*δ^2) := by
  let A := repairAmp M j δ τ
  let Z := R.R τ - A • V
  have he' : Z =ᶠ[𝓝 x] fun y => R.R τ y - δ • M.correction T j (τ/δ^2) y := by
    filter_upwards [D.isOpen.mem_nhds hx] with y hy
    rw [he (τ/δ^2) (subset_closure hy),Pi.smul_apply,smul_smul]
    rfl
  have h := M.correction_error T j R hr ht hx
  have h₁ : ‖Z x‖ ≤ C*δ^2 := by rw [he'.eq_of_nhds]; exact h.1
  have h₂ : ‖fderiv ℝ Z x‖ ≤ C*δ^2 := by rw [he'.fderiv_eq]; exact h.2
  have hm := (show Regular R.R from R.repair).slice τ
  have hZ : Osc.mixed G.slice R.R τ x - A • repairMix G V τ x =
      fderiv ℝ (G.slice τ) x (Z x) + fderiv ℝ Z x (G.slice τ x) := by
    unfold Z repairMix Osc.mixed
    rw [fderiv_sub (hm.differentiable (by simp) x)
      ((hv.differentiable (by simp) x).const_smul A),
      fderiv_const_smul (hv.differentiable (by simp) x)]
    simp only [Pi.sub_apply,Pi.smul_apply,map_sub,map_smul,sub_apply,smul_apply,smul_add]
    abel
  rw [hZ]
  have h₃ := mul_le_mul_of_nonneg_left h₁ (norm_nonneg (fderiv ℝ (G.slice τ) x))
  have h₄ := mul_le_mul_of_nonneg_right h₂ (norm_nonneg (G.slice τ x))
  refine (norm_add_le _ _).trans ((add_le_add
    (((fderiv ℝ (G.slice τ) x).le_opNorm _).trans h₃)
    (((fderiv ℝ Z x).le_opNorm _).trans h₄)).trans ?_)
  linarith only [mul_le_mul_of_nonneg_right hg ((norm_nonneg _).trans h₁)]

end NavierStokes.Harmonic
