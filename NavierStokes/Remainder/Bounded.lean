module

public import NavierStokes.Remainder.Hardy
public import NavierStokes.Remainder.SlowForward
public import NavierStokes.Spaces.VDensity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Control of both mixed transport terms by Hardy's inequality -/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ContDiff RealInnerProductSpace ENNReal
noncomputable section

namespace NavierStokes.Remainder

open Domain Strong Linear

variable {d : ℕ} {D : Domain d} {G : Background d} {a b s t δ C H M : ℝ}
    {v : D.VGraph} {W : Point d → Point d} {hd : d = 2 ∨ d = 3}
    {N : D.VGraph →L[ℝ] D.Velocity →L[ℝ] D.Velocity}


def driftFactor (H M : ℝ) := Real.sqrt (3+3*M^2+3*M^2*H^2)

private theorem point_bound {r ρ : ℝ} (w z : Point d) (X A : Point d →L[ℝ] Point d)
    (hδ : 0 < δ) (h1 : δ ≤ 1) (hr : 0 ≤ r) (hρ : ‖w‖ = ρ*r)
    (hz : δ*‖z‖ ≤ M) (ha : δ*ρ*‖A‖ ≤ M) :
    δ^2 * ‖w - X z - A w‖^2 ≤
      (3+3*M^2)*(‖w‖^2 + ‖X‖^2) + 3*M^2*‖r‖^2 := by
  have hM := (show 0 ≤ δ*‖z‖ by positivity).trans hz
  have hw := mul_le_of_le_one_left (norm_nonneg w) h1
  have hx : δ*‖X z‖ ≤ M*‖X‖ := by
    linarith only [mul_le_mul_of_nonneg_left (X.le_opNorm z) hδ.le,
      mul_le_mul_of_nonneg_right hz (norm_nonneg X)]
  have hv : δ*‖A w‖ ≤ M*r := by
    have he := mul_le_mul_of_nonneg_left (A.le_opNorm w) hδ.le
    rw [hρ] at he
    linarith only [he,mul_le_mul_of_nonneg_right ha hr]
  have hh : δ*‖w - X z - A w‖ ≤ ‖w‖ + M*‖X‖ + M*r := by
    have h := (norm_sub_le (w-X z) (A w)).trans (add_le_add_left (norm_sub_le w (X z)) _)
    linarith only [mul_le_mul_of_nonneg_left h hδ.le,hw,hx,hv]
  rw [← mul_pow,Real.norm_eq_abs,sq_abs]
  refine (pow_le_pow_left₀ (by positivity) hh 2).trans ?_
  linarith only [sq_nonneg (‖w‖-M*‖X‖),sq_nonneg (‖w‖-M*r),sq_nonneg (M*‖X‖-M*r),
    sq_nonneg (M*‖w‖),sq_nonneg ‖X‖]

private theorem vel_sq {E : Type} [NormedAddCommGroup E] (v : D.Bulk E) :
    Integrable (fun x => ‖v x‖^2) D.bulk :=
  (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable v)).mp (Lp.memLp _)

variable [NeZero d]

private theorem forward_rep (ha : D.SmoothSolenoidal (G.slice t))
    (hδ : 0 < δ) (h1 : δ ≤ 1) (hH : 0 < H) (hh : D.Hardy H)
    (hz : ∀ x ∈ D.carrier, δ*‖G.slice t x‖ ≤ M)
    (hb : ∀ x ∈ D.carrier, δ*D.wallDist x*‖fderiv ℝ (G.slice t) x‖ ≤ M)
    (hv : D.Represents v.val W) :
    δ * ‖G.forward D t v‖ ≤ driftFactor H M * ‖v‖ := by
  obtain ⟨r,hr,he⟩ := hh v
  have hi := (D.traceEnergy_integrable hv.1).const_mul (3+3*M^2)
  have hj := (vel_sq r).const_mul (3*M^2)
  have hl := (vel_sq (G.forward D t v)).const_mul (δ^2)
  have hu : ∀ᵐ x ∂D.bulk, δ^2 * ‖G.forward D t v x‖^2 ≤
      (3+3*M^2)*traceEnergy W x + 3*M^2*‖r x‖^2 := by
    filter_upwards [ae_restrict_mem D.isOpen.measurableSet,G.forward_smooth_ae ha hv,
      hv.2.1,he] with x hx hf hw h
    rw [hf]
    apply point_bound _ _ _ _ hδ h1 h.1 _ (hz x hx) (hb x hx)
    rw [← hw]
    exact h.2
  unfold driftFactor
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity),l2_norm_sq,← integral_const_mul]
  refine (integral_mono_ae hl (hi.add hj) hu).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add hi hj,integral_const_mul,integral_const_mul,← l2_norm_sq]
  have h₁ := mul_le_mul_of_nonneg_left hv.energy_le (show 0 ≤ 3+3*M^2 by positivity)
  have h₂ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hr 2)
    (show 0 ≤ 3*M^2 by positivity)
  change (3+3*M^2) * _ ≤ (3+3*M^2)*‖v‖^2 at h₁
  linarith only [h₁,h₂]

theorem forward_bound (ha : D.SmoothSolenoidal (G.slice t))
    (hδ : 0 < δ) (h1 : δ ≤ 1) (hH : 0 < H) (hh : D.Hardy H)
    (hz : ∀ x ∈ D.carrier, δ*‖G.slice t x‖ ≤ M)
    (hb : ∀ x ∈ D.carrier, δ*D.wallDist x*‖fderiv ℝ (G.slice t) x‖ ≤ M)
    (v : D.VGraph) :
    δ * ‖G.forward D t v‖ ≤ driftFactor H M * ‖v‖ := by
  obtain ⟨w,hw,ht⟩ := D.VGraph_smooth_approx v
  refine le_of_tendsto_of_tendsto
    (((G.forward D t).continuous.tendsto _ |>.comp ht).norm.const_mul δ)
    (ht.norm.const_mul _) (Eventually.of_forall fun n => ?_)
  obtain ⟨W,hW,_⟩ := (D.mem_smoothSolenoidalJets_iff _).mp (hw n)
  exact forward_rep ha hδ h1 hH hh hz hb hW

end NavierStokes.Remainder
