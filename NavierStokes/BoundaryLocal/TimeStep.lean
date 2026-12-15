module

public import NavierStokes.BoundaryLocal.LocalForm
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # One time derivative at a positive distance from the initial time -/

@[expose] public section

open Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology ContDiff

noncomputable section

namespace NavierStokes.Linear

open Strong Stokes

variable {V H : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {i : V →L[ℝ] H} {B : ℝ → V →L[ℝ] H} {f g : ℝ → H}
  {a b s t M R : ℝ} {w : ℝ → V} {x : V} {d : ℝ → H} {I : Set ℝ}

omit [InnerProductSpace ℝ H] in
theorem time_norm_add (hab : a ≤ b) (hlen : b-a ≤ 1)
    (hf : MemLp f 2 (timeMeasure a b)) (hg : MemLp g 2 (timeMeasure a b))
    (hM : 0 ≤ M) (he : ∀ t ∈ Icc a b, ‖f t‖ ≤ ‖g t‖ + M) :
    ‖hf.toLp f‖ ≤ ‖hg.toLp g‖ + M := by
  obtain ⟨F,hF,hb⟩ := norm_dominated hab (hg.toLp _) zero_le_one hM hf.aestronglyMeasurable
    (f := f) (by
      filter_upwards [hg.coeFn_toLp,ae_restrict_mem measurableSet_Ioo] with t ht hm
      rw [one_mul,ht]
      exact he t (Ioo_subset_Icc_self hm))
  rw [one_mul] at hb
  rw [show hf.toLp f = F from Lp.ext (hf.coeFn_toLp.trans hF.symm)]
  exact hb.trans (add_le_add le_rfl (mul_le_of_le_one_right hM
    (by simpa using Real.sqrt_le_sqrt hlen)))

omit [InnerProductSpace ℝ H] in
theorem time_norm_bound (hab : a ≤ b) (hlen : b-a ≤ 1)
    (hf : MemLp f 2 (timeMeasure a b)) (hM : 0 ≤ M)
    (he : ∀ t ∈ Icc a b, ‖f t‖ ≤ M) : ‖hf.toLp f‖ ≤ M := by
  have hz : MemLp (0 : ℝ → H) 2 (timeMeasure a b) := MemLp.zero
  simpa using time_norm_add hab hlen hf hz hM (fun t ht => by simpa using he t ht)

def temporalConstant (M : ℝ) := 4 * Real.exp (2*M^2) * (3+2*M)

theorem temporalConstant_pos (hM : 0 ≤ M) : 0 < temporalConstant M := by
  unfold temporalConstant
  positivity

variable [CompleteSpace H] [CompleteSpace V]

theorem rate_norm_bound (h : StrongSolution i a b x f w d)
    (hc : IsCompactOperator i) (hi : Function.Injective i)
    (hab : a ≤ b) (hf : MemLp f 2 (timeMeasure a b)) :
    ‖h.rate.toLp d‖ ≤ ‖x‖ + ‖hf.toLp f‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  nlinarith only [h.derivative_bound hc hi hf hab,
    mul_nonneg (norm_nonneg x) (norm_nonneg (hf.toLp f))]

theorem LocalForm.deriv_bound (h : LocalForm i B I w f)
    (hc : IsCompactOperator i) (hi : Function.Injective i)
    (hB : ContDiff ℝ ∞ B) (hst : s < t) (hlen : t-s ≤ 1) (hI : Icc s t ⊆ I)
    (hM : 0 ≤ M) (hR : 0 ≤ R) (hb : ∀ z ∈ Icc s t, ‖B z‖ ≤ M ∧ ‖deriv B z‖ ≤ M)
    (hw : ∀ z ∈ Icc s t, ‖w z‖ ≤ R ∧ ‖f z‖ ≤ R ∧ ‖deriv f z‖ ≤ R) :
    ‖deriv w t‖ ≤ temporalConstant M * R / (t-s) := by
  let ψ := fun r : ℝ => r-s
  have hψ : ContDiff ℝ ∞ ψ := contDiff_id.sub contDiff_const
  let g := fun r => ψ r • (deriv f r + deriv B r (w r)) + deriv ψ r • i (deriv w r)
  have hsol := h.solution hI
  have hder := ((h.diff hB).mul hψ).solution hI
  have hf := rhs_mem (hB.continuous.continuousOn)
    (f := f) (Energy.Galerkin.continuous_memLp_two
      (h.source.continuousOn.mono hI) |>.mono_measure
        (Measure.restrict_mono Ioo_subset_Icc_self le_rfl)) hsol.strong.continuous
  have hg : MemLp g 2 (timeMeasure s t) :=
    (Energy.Galerkin.continuous_memLp_two
      (((h.diff hB).mul hψ).source.continuousOn.mono hI)).mono_measure
        (Measure.restrict_mono Ioo_subset_Icc_self le_rfl)
  have he {v : ℝ} (hv : v ∈ Icc s t) (A : V →L[ℝ] H) (ha : ‖A‖ ≤ M) :
      ‖A (w v)‖ ≤ M * R := (A.le_opNorm _).trans
    (mul_le_mul ha (hw v hv).1 (norm_nonneg _) hM)
  have hu := time_norm_bound hst.le hlen hf (by positivity : 0 ≤ R+M*R) (fun v hv =>
    (norm_add_le _ _).trans (add_le_add (hw v hv).2.1 (he hv _ (hb v hv).1)))
  have hd := (rate_norm_bound hsol.strong hc hi hst.le hf).trans
    (add_le_add (hw s (left_mem_Icc.mpr hst.le)).1 hu)
  have ht := time_norm_add hst.le hlen hg hsol.strong.rate (by positivity : 0 ≤ R+M*R)
    (by
      intro v hv
      have hp : ‖ψ v‖ ≤ 1 := by
        rw [Real.norm_of_nonneg (show 0 ≤ ψ v from sub_nonneg.mpr hv.1)]
        exact (sub_le_sub_right hv.2 s).trans hlen
      have hp' : deriv ψ v = 1 := ((hasDerivAt_id' v).sub_const s).deriv
      unfold g
      rw [hp',one_smul,Function.comp_apply,add_comm]
      refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
      rw [norm_smul]
      exact (mul_le_of_le_one_left (norm_nonneg _) hp).trans
        ((norm_add_le _ _).trans (add_le_add (hw v hv).2.2 (he hv _ (hb v hv).2))))
  have hw' := hder.form_bound hc hi hB.continuous.continuousOn hg (fun r hr =>
    (hb r hr).1) (right_mem_Icc.mpr hst.le)
  rw [Pi.smul_apply',Pi.smul_apply',show ψ s = 0 from sub_self _,zero_smul,norm_zero,
    max_eq_right (norm_nonneg _),norm_smul,
    Real.norm_of_nonneg (show 0 ≤ ψ t from sub_nonneg.mpr hst.le)] at hw'
  have hν : weight s M t ≤ Real.exp (2*M^2) :=
    Real.exp_le_exp.mpr (mul_le_of_le_one_right (by positivity) hlen)
  apply (le_div_iff₀ (sub_pos.mpr hst)).mpr
  rw [mul_comm]
  refine hw'.trans ((mul_le_mul (mul_le_mul_of_nonneg_left hν (by norm_num : (0:ℝ) ≤ 4))
    (ht.trans (add_le_add hd le_rfl)) (norm_nonneg _) (by positivity)).trans_eq ?_)
  unfold temporalConstant
  ring

end NavierStokes.Linear
