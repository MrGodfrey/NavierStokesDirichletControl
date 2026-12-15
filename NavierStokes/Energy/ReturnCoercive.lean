module

public import NavierStokes.Spaces.ConvectionDual
public import NavierStokes.Energy.PhysicalStage
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A strictly positive defect away from the initial H¹ state

Write z for the difference from a fixed V datum y. Whenever its kinetic
norm tends to zero while its H¹ norm stays away from zero, the fixed
load becomes small relative to the quadratic H¹ norm. The same holds
for convection by interpolation after normalization. The resulting
pointwise estimate only uses the weak equation tested against y.
-/

@[expose] public section

open Set Filter MeasureTheory
open scoped Topology RealInnerProductSpace InnerProductSpace

noncomputable section
namespace NavierStokes.Domain

variable {d : ℕ} (D : Domain d) (hd : d = 2 ∨ d = 3)

/-- The force obtained from the fixed field alone. -/
def restingLoad (y : D.VGraph) : D.VDual :=
  D.load (D.VEmbed y) - InnerProductSpace.toDual ℝ D.VGraph y - D.trilinear hd y y

theorem restingLoad_apply (y v : D.VGraph) :
    D.restingLoad hd y v = -⟪y.val.snd,v.val.snd⟫ - D.trilinear hd y y v := by
  simp only [restingLoad,sub_apply,D.load_apply,InnerProductSpace.toDual_apply_apply,
    D.VGraph_inner]
  ring

def testedRate (y v : D.VGraph) : ℝ :=
  ⟪y.val.snd,v.val.snd⟫ + D.trilinear hd v v y

private theorem convect_translate (y v : D.VGraph) :
    D.trilinear hd (v-y) (v-y) y =
      D.trilinear hd v v y + D.trilinear hd y y (v-y) := by
  simp only [map_sub, sub_apply, D.trilinear_diag hd]
  linarith only [D.trilinear_skew hd y v y]

private theorem norm_translate {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (v y : E) (a b c : ℝ) :
    ‖v‖^2 - (⟪y,v⟫ + a) = c + ‖v-y‖^2 - c -
      (-⟪y,v-y⟫ - b) - (a+b) := by
  rw [inner_sub_right, norm_sub_sq_real, real_inner_self_eq_norm_sq,real_inner_comm v y]
  ring

theorem rate_expansion (y v : D.VGraph) :
    ‖v.val.snd‖^2 - D.testedRate hd y v =
      ‖v-y‖^2 - ‖D.VEmbed (v-y)‖^2 - D.restingLoad hd y (v-y) -
        D.trilinear hd (v-y) (v-y) y := by
  simp only [testedRate, D.VGraph_norm_sq (v-y),D.restingLoad_apply,D.convect_translate hd y v]
  exact norm_translate v.val.snd y.val.snd _ _ _

omit hd in
theorem small_load_unit (F : D.VDual) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ w : D.VGraph, ‖w‖ = 1 → ‖D.VEmbed w‖ < δ → |F w| ≤ ε := by
  obtain ⟨f,hf⟩ := D.load_approx F (half_pos hε)
  have hp : 0 < ‖f‖ + 1 := by positivity
  refine ⟨(ε/2) / (‖f‖+1),div_pos (half_pos hε) hp,fun w hw hs => ?_⟩
  have hm := (lt_div_iff₀ hp).mp hs
  have he := D.load_estimate hf.le w
  rw [hw,mul_one] at he
  linarith only [he,hm,norm_nonneg (D.VEmbed w)]

theorem small_convection_unit (y : D.VGraph) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ w : D.VGraph, ‖w‖ = 1 → ‖D.VEmbed w‖ < δ →
      |D.trilinear hd w w y| ≤ ε := by
  let B := fun r : ℝ => interpolationConst d * r ^ (1 - (d : ℝ)/4)
  have ha : 0 < 1 - (d : ℝ)/4 := by rcases hd with rfl | rfl <;> norm_num
  have hb : Continuous B := continuous_const.mul (continuous_id.rpow_const (fun _ => Or.inr ha.le))
  have hc : Continuous (fun r => (d : ℝ) * B r * B r * ‖y‖) :=
    ((continuous_const.mul hb).mul hb).mul continuous_const
  have h0 : (d : ℝ) * B 0 * B 0 * ‖y‖ = 0 := by simp [B,Real.zero_rpow ha.ne']
  obtain ⟨δ,hδ,hnear⟩ := Metric.eventually_nhds_iff.mp
    ((hc.tendsto 0).eventually (gt_mem_nhds (h0.trans_lt hε)))
  refine ⟨δ,hδ,fun w hw hs => ?_⟩
  have hsmall := hnear (y := ‖D.VEmbed w‖) (by simpa using hs)
  have hbound : ‖D.VEmbedFour hd w‖ ≤ B ‖D.VEmbed w‖ := by
    apply (D.VEmbedFour_interpolation hd w).trans
    have he : ‖w.val.snd‖ ≤ 1 := (WithLp.norm_snd_le D.Velocity w.val).trans_eq hw
    exact mul_le_of_le_one_right (mul_nonneg (interpolationConst_nonneg d)
      (Real.rpow_nonneg (norm_nonneg _) _))
      (Real.rpow_le_one (norm_nonneg _) he (by positivity))
  rw [← Real.norm_eq_abs]
  apply ((D.trilinear hd w w).le_opNorm y).trans
  refine le_trans (mul_le_mul_of_nonneg_right (D.trilinear_dual_le hd w w) (norm_nonneg _)) ?_
  exact le_trans (mul_le_mul_of_nonneg_right (mul_le_mul
    (mul_le_mul_of_nonneg_left hbound (Nat.cast_nonneg d)) hbound (norm_nonneg _)
      (mul_nonneg (Nat.cast_nonneg d) ((norm_nonneg _).trans hbound))) (norm_nonneg _)) hsmall.le


private theorem scaled_estimate {r ε m p q : ℝ} (hr : ε ≤ r) (he : 0 < ε)
    (hm : 0 ≤ m) (hm' : m ≤ 1/2) (hp : |p| ≤ ε/4) (hq : |q| ≤ 1/4) :
    ε^2 / 4 ≤ r^2 - (r*m)^2 - r*p - r*(r*q) := by
  have hr' := he.le.trans hr
  have hx := mul_le_mul_of_nonneg_left (le_trans (le_abs_self p) hp) hr'
  have hy := mul_le_mul_of_nonneg_left (le_trans (le_abs_self q) hq) (sq_nonneg r)
  have hz := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hm hm' 2) (sq_nonneg r)
  nlinarith only [hx, hy, hz, mul_le_mul_of_nonneg_left hr hr', pow_le_pow_left₀ he.le hr 2]

private theorem small_mass_unit {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (J : X →L[ℝ] Y) (P Q : X → ℝ)
    (p1 : ∀ (r : ℝ) x, P (r • x) = r * P x)
    (q2 : ∀ (r : ℝ) x, Q (r • x) = r * (r * Q x))
    {ε : ℝ} (he : 0 < ε)
    (hp : ∃ a : ℝ, 0 < a ∧ ∀ w : X, ‖w‖ = 1 → ‖J w‖ < a → |P w| ≤ ε/4)
    (hq : ∃ b : ℝ, 0 < b ∧ ∀ w : X, ‖w‖ = 1 → ‖J w‖ < b → |Q w| ≤ 1/4) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ z : X, ε ≤ ‖z‖ → ‖J z‖ < δ →
      ε^2 / 4 ≤ ‖z‖^2 - ‖J z‖^2 - P z - Q z := by
  obtain ⟨a,ha,hf⟩ := hp
  obtain ⟨b,hb,ht⟩ := hq
  let c := min ((1:ℝ)/2) (min a b)
  have hc : 0 < c := lt_min (by norm_num) (lt_min ha hb)
  refine ⟨ε*c,mul_pos he hc,fun z hz hm => ?_⟩
  have hz' := he.trans_le hz
  let w := ‖z‖⁻¹ • z
  have hw : ‖w‖ = 1 := by
    unfold w
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hz'.le),
      inv_mul_cancel₀ hz'.ne']
  have heq : ‖z‖ • w = z := smul_inv_smul₀ hz'.ne' z
  have hemb : ‖J z‖ = ‖z‖ * ‖J w‖ := by
    have hh := congrArg (fun v => ‖J v‖) heq
    simp only [map_smul,norm_smul,Real.norm_of_nonneg (norm_nonneg _)] at hh
    exact hh.symm
  have hwm : ‖J w‖ < c := by
    apply lt_of_mul_lt_mul_left _ hz'.le
    rw [← hemb]
    exact hm.trans_le (mul_le_mul_of_nonneg_right hz hc.le)
  obtain ⟨hc',hed⟩ := lt_min_iff.mp hwm
  obtain ⟨hfa,hfb⟩ := lt_min_iff.mp hed
  have hF : P z = ‖z‖ * P w := (congrArg P heq.symm).trans (p1 _ _)
  have hT : Q z = ‖z‖ * (‖z‖ * Q w) := (congrArg Q heq.symm).trans (q2 _ _)
  rw [hemb,hF,hT]
  exact scaled_estimate hz he (norm_nonneg _) hc'.le (hf w hw hfa) (ht w hw hfb)

theorem small_mass_defect (F : D.VDual) (y : D.VGraph) {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ z : D.VGraph, ε ≤ ‖z‖ → ‖D.VEmbed z‖ < δ →
    ε^2 / 4 ≤ ‖z‖^2 - ‖D.VEmbed z‖^2 - F z - D.trilinear hd z z y := by
  apply small_mass_unit D.VEmbed F (fun w => D.trilinear hd w w y) _ _ he
  · exact D.small_load_unit F (show 0 < ε/4 by positivity)
  · exact D.small_convection_unit hd y (show 0 < (1:ℝ)/4 by norm_num)
  · exact fun r x => F.map_smul r x
  · intro r x
    simp only [map_smul,smul_apply,smul_eq_mul]

/-- A uniform positive gap in the energy integrand as long as the H¹
distance from y is at least ε and the L² distance is small enough. -/
theorem return_coercive (y : D.VGraph) {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ v : D.VGraph, ε ≤ ‖v-y‖ → ‖D.VEmbed (v-y)‖ < δ →
      ε^2 / 4 ≤ ‖v.val.snd‖^2 - D.testedRate hd y v := by
  obtain ⟨δ,hδ,h⟩ := D.small_mass_defect hd (D.restingLoad hd y) y he
  refine ⟨δ,hδ,fun v hv hs => ?_⟩
  rw [D.rate_expansion]
  exact h _ hv hs

end NavierStokes.Domain
