module

public import NavierStokes.Energy.PairingWeak
public import NavierStokes.Energy.WeakPaths
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# Strong convergence in mass from a uniform test-ball estimate

Apply the dual estimate to the difference of the two lifted states. This
gives a Cauchy sequence in the mass path space, identified a.e. using the
already constructed pointwise weak limit.
-/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace

namespace NavierStokes.Energy.Galerkin

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {i : V →L[ℝ] H} {a b C : ℝ} {v : ℕ → ℝ → V} {U : ℕ → ℝ → H}

private theorem l1_le_sq {μ : Measure ℝ} [IsFiniteMeasure μ]
    {g : ℝ → V} (hg : MemLp g 2 μ) :
    (∫ t, ‖g t‖ ∂μ) ≤ μ.real univ + ‖hg.toLp _‖ ^ 2 := by
  have hg' : MemLp g (↑(2 : ℕ)) μ := by simpa
  have hi : Integrable (fun t => ‖g t‖ ^ 2) μ := hg'.integrable_norm_pow (by decide)
  have hi' := hg.integrable (by norm_num)
  have h := integral_mono hi'.norm ((integrable_const (1 : ℝ)).add hi)
    (fun t => show ‖g t‖ ≤ 1 + ‖g t‖ ^ 2 by nlinarith [sq_nonneg (‖g t‖ - 1)])
  simp only [Pi.add_apply] at h
  rw [integral_add (integrable_const (1 : ℝ)) hi, integral_const, smul_eq_mul,
    mul_one, ← norm_toLp_sq_eq_integral hg] at h
  exact h

private theorem mass_dist_sq {μ : Measure ℝ} [IsFiniteMeasure μ]
    {x : ℝ → V} {y : ℝ → H} {δ : ℝ} (hx : MemLp x 2 μ) (hy : MemLp y 2 μ)
    (hδ : 0 ≤ δ) (h : ∀ᵐ t ∂μ, ‖y t‖ ^ 2 ≤ δ * ‖x t‖) :
    ‖hy.toLp _‖ ^ 2 ≤ δ * (μ.real univ + ‖hx.toLp _‖ ^ 2) := by
  have hy' : MemLp y (↑(2 : ℕ)) μ := by simpa
  have hi : Integrable (fun t => ‖y t‖ ^ 2) μ := hy'.integrable_norm_pow (by decide)
  have hle := integral_mono_ae hi ((hx.integrable (by norm_num)).norm.const_mul δ) h
  rw [integral_const_mul, ← norm_toLp_sq_eq_integral hy] at hle
  exact hle.trans (mul_le_mul_of_nonneg_left (l1_le_sq hx) hδ)

theorem PairingCauchy.cauchy_L2 (h : PairingCauchy i U a b)
    (he : ∀ n t, U n t = i (v n t))
    (hv : ∀ n, MemLp (v n) 2 (timeMeasure a b))
    (hb : ∀ n, lpNorm (v n) 2 (timeMeasure a b) ≤ C)
    (hu : ∀ n, MemLp (U n) 2 (timeMeasure a b)) :
    CauchySeq (fun n => (hu n).toLp _) := by
  refine Metric.cauchySeq_iff.mpr fun ε hε => ?_
  let R := (timeMeasure a b).real univ + (2 * C) ^ 2
  have hr : 0 ≤ R := add_nonneg measureReal_nonneg (sq_nonneg _)
  let δ := ε ^ 2 / (R + 1)
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨N, hN⟩ := h.scaled hδ
  refine ⟨N, fun m hm n hn => ?_⟩
  have hsmall : ∀ᵐ t ∂timeMeasure a b, ‖(U m - U n) t‖ ^ 2 ≤ δ * ‖(v m - v n) t‖ := by
    refine (ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun t ht => ?_)
    have hs := hN m hm n hn t (Ioo_subset_Icc_self ht) (v m t - v n t)
    rw [map_sub, ← he, ← he, real_inner_self_eq_norm_sq, abs_of_nonneg (sq_nonneg _)] at hs
    exact hs
  have hdist := mass_dist_sq ((hv m).sub (hv n)) ((hu m).sub (hu n)) hδ.le hsmall
  rw [(hu m).toLp_sub (hu n), (hv m).toLp_sub (hv n)] at hdist
  have hvb (k : ℕ) : ‖(hv k).toLp _‖ ≤ C := by rw [Lp.norm_toLp]; exact hb k
  have hd : ‖(hv m).toLp _ - (hv n).toLp _‖ ≤ 2 * C := by
    rw [two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (hvb m) (hvb n))
  have hr' : δ * R < ε ^ 2 := by
    have hh : δ * (R + 1) = ε ^ 2 := div_mul_cancel₀ _ (by positivity)
    linarith
  rw [dist_eq_norm]
  refine lt_of_pow_lt_pow_left₀ 2 hε.le ?_
  exact hdist.trans_lt ((mul_le_mul_of_nonneg_left (add_le_add_right
    (pow_le_pow_left₀ (norm_nonneg _) hd 2) _) hδ.le).trans_lt hr')

variable [CompleteSpace H]

theorem strong_of_cauchy {u : ℝ → H} (hu : ∀ n, MemLp (U n) 2 (timeMeasure a b))
    (hc : CauchySeq (fun n => (hu n).toLp _))
    (hw : ∀ z, TendstoUniformlyOn (fun n t => ⟪z, U n t⟫)
      (fun t => ⟪z, u t⟫) atTop (Icc a b)) :
    MemLp u 2 (timeMeasure a b) ∧
      Tendsto (fun n => lpNorm (fun t => U n t - u t) 2 (timeMeasure a b)) atTop (𝓝 0) := by
  obtain ⟨w, hlim⟩ := cauchySeq_tendsto_of_complete hc
  obtain ⟨φ, hφ, he⟩ := (tendstoInMeasure_of_tendsto_Lp hlim).exists_seq_tendsto_ae
  have heq : (w : ℝ → H) =ᵐ[timeMeasure a b] u := by
    have hcoe := ae_all_iff.mpr (fun n => (hu (φ n)).coeFn_toLp)
    filter_upwards [he, hcoe, ae_restrict_mem measurableSet_Ioo] with t ht hct hm
    have hst : Tendsto (fun n => U (φ n) t) atTop (𝓝 (w t)) :=
      ht.congr hct
    refine ext_inner_left ℝ fun z => ?_
    exact tendsto_nhds_unique (tendsto_const_nhds.inner hst)
      (((hw z).tendsto_at (Ioo_subset_Icc_self hm)).comp hφ.tendsto_atTop)
  have hmem := (Lp.memLp w).ae_eq heq
  have hew : hmem.toLp _ = w := Lp.ext (hmem.coeFn_toLp.trans heq.symm)
  refine ⟨hmem, ?_⟩
  apply (tendsto_iff_norm_sub_tendsto_zero.mp hlim).congr
  intro n
  rw [← hew, ← (hu n).toLp_sub hmem, Lp.norm_toLp]
  rfl

/-- Compactness criterion with tests in the compactly embedded space.
The limit is represented at every time, including both endpoints. -/
theorem compact_pairings (hi : IsCompact (closure (i '' Metric.closedBall (0 : V) 1)))
    (h : PairingEquicontinuous i (fun n t => i (v n t)) a b)
    (hv : ∀ n, MemLp (v n) 2 (timeMeasure a b))
    (hb : ∀ n, lpNorm (v n) 2 (timeMeasure a b) ≤ C)
    {M : ℝ} (hM : 0 ≤ M) (hm : ∀ n t, t ∈ Icc a b → ‖i (v n t)‖ ≤ M) :
    ∃ (φ : ℕ → ℕ) (u : ℝ → H), StrictMono φ ∧ MemLp u 2 (timeMeasure a b) ∧
      Tendsto (fun n => lpNorm (fun t => i (v (φ n) t) - u t) 2 (timeMeasure a b))
        atTop (𝓝 0) ∧
      ∀ z : H, TendstoUniformlyOn (fun n t => ⟪z, i (v (φ n) t)⟫)
        (fun t => ⟪z, u t⟫) atTop (Icc a b) := by
  obtain ⟨φ, hφ, hc⟩ := h.ascoli hi hM hm
  have hmem := fun n => (hv (φ n)).continuousLinearMap_comp i
  have hC := hc.cauchy_L2 (v := v ∘ φ) (fun _ _ => rfl)
    (fun n => hv (φ n)) (fun n => hb (φ n)) hmem
  obtain ⟨u, hw⟩ := hc.weakLimit (fun n t _ => ⟨v (φ n) t, rfl⟩)
    hM (fun n => hm (φ n))
  obtain ⟨hu, hstrong⟩ := strong_of_cauchy (U := fun n t => i (v (φ n) t)) hmem hC hw
  exact ⟨φ, u, hφ, hu, hstrong, hw⟩

end NavierStokes.Energy.Galerkin
