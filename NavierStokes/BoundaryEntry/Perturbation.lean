module

public import NavierStokes.Remainder.Continuation
public import NavierStokes.Energy.BootstrapBarrier
public import NavierStokes.BoundaryLocal.TimeBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Stability for an inhomogeneous drift with an integrated bound

The difference has zero boundary values. A single threshold works for all
drifts in an L² ball, even when their pointwise bounds are arbitrarily large.
-/

@[expose] public section

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology
noncomputable section

namespace NavierStokes.Linear.Boundary.Entry

open Remainder Stokes

variable {a b u v M δ : ℝ}

private def cum {E : Type} [NormedAddCommGroup E] (a : ℝ) (f : ℝ → E) (t : ℝ) :=
  2 * ∫ s in a..t, ‖f s‖ ^ 2

private theorem cum_sub {E : Type} [NormedAddCommGroup E] {f : ℝ → E}
    (hf : MemLp f 2 (timeMeasure a b)) (hu : a ≤ u) (hv : a ≤ v) (hub : u ≤ b) (hvb : v ≤ b) :
    cum a f v - cum a f u = 2 * ∫ s in u..v, ‖f s‖ ^ 2 := by
  unfold cum
  rw [← mul_sub,intervalIntegral.integral_interval_sub_left
    (sq_interval (hf.mono_measure (timeMeasure_mono le_rfl hvb)) hv)
    (sq_interval (hf.mono_measure (timeMeasure_mono le_rfl hub)) hu)]

private theorem cum_mono {E : Type} [NormedAddCommGroup E] {f : ℝ → E}
    (hf : MemLp f 2 (timeMeasure a b)) : MonotoneOn (cum a f) (Icc a b) := by
  intro s hs t ht hst
  rw [← sub_nonneg,cum_sub hf hs.1 ht.1 hs.2 ht.2]
  exact mul_nonneg (by norm_num) (intervalIntegral.integral_nonneg hst fun _ _ => sq_nonneg _)

private theorem cum_bound {E : Type} [NormedAddCommGroup E] {f : ℝ → E}
    (hf : TimeBound a b f M) (hab : a ≤ b) :
    cum a f b - cum a f a ≤ 2 * M^2 := by
  obtain ⟨hf,hM⟩ := hf
  rw [cum_sub hf le_rfl hab hab le_rfl,← norm_sq_interval hf hab]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hM _) (by norm_num)

variable {V H : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {i : V →L[ℝ] H} {N : V →L[ℝ] H →L[ℝ] H} {B : ℝ → V →L[ℝ] H}
    {x : V} {w : ℝ → V} {d g f : ℝ → H}

omit [CompleteSpace V] [CompleteSpace H] in
private theorem form_le (L : V →L[ℝ] H) (y : V) (p q r : H)
    (he : p + q = r + L y - N y q)
    (hy : ‖y‖ < (2*‖N‖+1)⁻¹) (hm : ‖y‖^2 ≤ M) :
    2*⟪p,q⟫ ≤ 2*‖L‖^2*M + 2*‖r‖^2 := by
  rw [← one_div,lt_div_iff₀ (by positivity)] at hy
  have hn : ‖N y q‖ ≤ (1/2)*‖q‖ := (N.le_opNorm₂ y q).trans
    (mul_le_mul_of_nonneg_right (by linarith only [hy,norm_nonneg y]) (norm_nonneg _))
  have h₁ := (real_inner_le_norm (L y) q).trans
    (mul_le_mul_of_nonneg_right (L.le_opNorm y) (norm_nonneg _))
  have h₂ := (real_inner_le_norm (-(N y q)) q).trans
    (mul_le_mul_of_nonneg_right ((norm_neg _).trans_le hn) (norm_nonneg _))
  rw [inner_neg_left] at h₂
  rw [eq_sub_iff_add_eq.mpr he]
  rw [inner_sub_left,inner_sub_left,inner_add_left,real_inner_self_eq_norm_sq]
  linarith only [h₁,h₂,real_inner_le_norm r q,mul_le_mul_of_nonneg_left hm (sq_nonneg ‖L‖),
    sq_nonneg (‖q‖-2*‖r‖),sq_nonneg (‖q‖-2*‖L‖*‖y‖)]

private theorem increment (hc : IsCompactOperator i) (hi : Function.Injective i)
    (hB : MemLp B 2 (timeMeasure a b)) (hf : MemLp f 2 (timeMeasure a b))
    (hw : Evolution i N B a b x f w d g) (hu : a ≤ u) (huv : u ≤ v) (hv : v ≤ b)
    (hsmall : ∀ t ∈ Ioo u v, ‖w t‖^2 < ((2*‖N‖+1)⁻¹)^2)
    (hmax : ∀ t ∈ Ioo u v, ‖w t‖^2 ≤ M) :
    ‖w v‖^2 ≤ ‖w u‖^2 + (cum a B v - cum a B u) * M + (cum a f v - cum a f u) := by
  have hm := timeMeasure_mono hu hv
  have h := hw.restrict hu huv hv
  have hb := sq_interval (hB.mono_measure hm) huv
  have hr := sq_interval (hf.mono_measure hm) huv
  have hle := intervalIntegral.integral_mono_ae_restrict huv (h.work_integrable huv)
    (((hb.const_mul 2).mul_const M).add (hr.const_mul 2)) (by
      rw [Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
      filter_upwards [h.equation,ae_restrict_mem measurableSet_Ioo] with t ht ht'
      exact form_le (B t) (w t) (d t) (g t) (f t) ht
        (lt_of_pow_lt_pow_left₀ 2 (by positivity) (hsmall t ht')) (hmax t ht'))
  rw [intervalIntegral.integral_add ((hb.const_mul 2).mul_const M) (hr.const_mul 2),
    intervalIntegral.integral_mul_const,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at hle
  rw [intervalIntegral.integral_const_mul] at hle
  rw [← intervalIntegral.integral_const_mul 2 (fun t => ⟪d t,g t⟫)] at hle
  rw [h.form_primitive hc hi (right_mem_Icc.mpr huv),
    cum_sub hB hu (hu.trans huv) (huv.trans hv) hv,cum_sub hf hu (hu.trans huv) (huv.trans hv) hv,
    add_assoc]
  exact add_le_add_right hle _


private theorem estimate (hc : IsCompactOperator i) (hi : Function.Injective i)
    {n : ℕ} (hn : 2 * M^2 ≤ (n : ℝ)/2)
    (hs : 2^n * (3 * δ^2) < ((2*‖N‖+1)⁻¹)^2)
    (hB : TimeBound a b B M) (hf : TimeBound a b f δ) (hx : ‖x‖ ≤ δ)
    (hab : a ≤ b) (hw : Evolution i N B a b x f w d g) :
    ∀ t ∈ Icc a b, ‖w t‖^2 ≤ 2^n * (3 * δ^2) := by
  have hP : ContinuousOn (cum a B) (Icc a b) :=
    ((Energy.Galerkin.primitive_ac (sq_interval hB.mem hab)).continuousOn.mono
      Icc_subset_uIcc).const_mul 2
  have hR : ‖w a‖^2 + (cum a f b - cum a f a) ≤ 3 * δ^2 := by
    rw [hw.initial]
    linarith only [pow_le_pow_left₀ (norm_nonneg _) hx 2,cum_bound hf hab]
  have hδ := mul_le_mul_of_nonneg_left hR (by positivity : (0:ℝ) ≤ 2^n)
  have h := Energy.stability_by_increments hab (hw.continuous.norm.pow 2)
    (fun _ _ => sq_nonneg _) hP (cum_mono hB.mem) (cum_mono hf.mem)
    ((cum_bound hB hab).trans hn) (hδ.trans_lt hs)
    (fun _ _ hu huv hv _ _ => increment hc hi hB.mem hf.mem hw hu huv hv)
  intro t ht
  have hF := cum_mono hf.mem ht (right_mem_Icc.mpr hab) ht.2
  exact (h t ht).1.trans ((mul_le_mul_of_nonneg_left
    (add_le_add_right (sub_le_sub hF le_rfl) _) (by positivity)).trans hδ)

omit [CompleteSpace V] [CompleteSpace H] in
private theorem restrict_time {E : Type} [NormedAddCommGroup E] {z : ℝ → E}
    (hz : TimeBound a b z M) (ht : v ≤ b) : TimeBound a v z M := by
  obtain ⟨hz,hM⟩ := hz
  have hm := timeMeasure_mono (le_refl a) ht
  refine ⟨hz.mono_measure hm,le_trans ?_ hM⟩
  rw [Lp.norm_toLp,Lp.norm_toLp]
  exact ENNReal.toReal_mono hz.eLpNorm_ne_top (eLpNorm_mono_measure _ hm)

/-- Uniform perturbation on a ball of drifts. The exponent depends on
the integrated drift bound alone. -/
theorem perturbation (hc : IsCompactOperator i) (hi : Function.Injective i)
    (hn : Strong.Relative i N) (M : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {a b : ℝ} {B : ℝ → V →L[ℝ] H} {f : ℝ → H} {x : V},
      a ≤ b → ContinuousOn B (Icc a b) → TimeBound a b B M →
      TimeBound a b f δ → ‖x‖ ≤ δ →
      ∃ w d g, Evolution i N B a b x f w d g ∧ ∀ t ∈ Icc a b, ‖w t‖ < η := by
  obtain ⟨n,hn'⟩ := exists_nat_gt (4*M^2)
  have hN : 2*M^2 ≤ (n : ℝ)/2 := by linarith only [hn']
  let R := min (((2*‖N‖+1)⁻¹)^2) (η^2)
  have hR : 0 < R := by unfold R; positivity
  have hf₀ : Continuous (fun s : ℝ => (2:ℝ)^n * (3*s^2)) :=
    continuous_const.mul (continuous_const.mul (continuous_id.pow 2))
  have h₁ : ∀ᶠ s in nhds (0:ℝ), 2^n * (3*s^2) < R :=
    hf₀.continuousAt.eventually (gt_mem_nhds (by simp [hR]))
  have h₂ : ∀ᶠ s in nhds (0:ℝ), s < η := gt_mem_nhds hη
  obtain ⟨δ,⟨hs,hδη⟩,hδ⟩ := (((h₁.and h₂).filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (s := Ioi (0:ℝ)) (a := 0))).exists
  have h₃ := hs.trans_le (min_le_left ..)
  have h₄ := hs.trans_le (min_le_right ..)
  refine ⟨δ,hδ,?_⟩
  intro a b B f x hab hcont hB hf hx
  have bound : ∀ t ∈ Icc a b, ∀ w d g, Evolution i N B a t x f w d g → ‖w t‖ ≤ η := by
    intro t ht w d g hw
    have h := estimate hc hi hN h₃ (restrict_time hB ht.2) (restrict_time hf ht.2) hx
      ht.1 hw t (right_mem_Icc.mpr ht.1)
    exact (lt_of_pow_lt_pow_left₀ 2 hη.le (h.trans_lt h₄)).le
  obtain ⟨w,d,g,hw⟩ := continue_of_bound hc hi hn hab hcont hf.mem (hx.trans hδη.le) bound
  refine ⟨w,d,g,hw,fun t ht => ?_⟩
  exact lt_of_pow_lt_pow_left₀ 2 hη.le
    ((estimate hc hi hN h₃ hB hf hx hab hw t ht).trans_lt h₄)

end NavierStokes.Linear.Boundary.Entry
