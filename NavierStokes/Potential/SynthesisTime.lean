module

public import NavierStokes.Potential.SynthesisApprox
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # Approximation in the time Cᵏ norm by compactly supported separated sums -/

@[expose] public section

open Set Filter Topology Metric MeasureTheory
open scoped ContDiff

noncomputable section

namespace NavierStokes.Synthesis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Submodule ℝ E} {I : Set ℝ} {f g : ℝ → E} {F G : ℕ → ℝ → E}
  {k : ℕ} {a b : ℝ}

/-- Uniform convergence of all time derivatives through order k. -/
structure TimeLimit (I : Set ℝ) (k : ℕ) (F : ℕ → ℝ → E) (f : ℝ → E) : Prop where
  smooth : ContDiff ℝ ∞ f
  seq : ∀ n, ContDiff ℝ ∞ (F n)
  conv : ∀ j ≤ k, TendstoUniformlyOn (fun n => iteratedDeriv j (F n))
    (iteratedDeriv j f) atTop I

theorem smooth_deriv (h : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (deriv f) :=
  (show ContDiff ℝ (∞+1) f by simpa using h).deriv'

theorem TimeLimit.base (h : TimeLimit I k F f) : TendstoUniformlyOn F f atTop I := by
  simpa using h.conv 0 (Nat.zero_le _)

theorem TimeLimit.lower (h : TimeLimit I (k+1) F f) : TimeLimit I k F f :=
  ⟨h.smooth,h.seq,fun j hj => h.conv j (Nat.le_succ_of_le hj)⟩

theorem TimeLimit.diff (h : TimeLimit I (k+1) F f) :
    TimeLimit I k (fun n => deriv (F n)) (deriv f) := by
  refine ⟨smooth_deriv h.smooth,fun n => smooth_deriv (h.seq n),?_⟩
  intro j hj
  simpa only [iteratedDeriv_succ'] using h.conv (j+1) (Nat.succ_le_succ hj)

theorem TimeLimit.succ (hf : ContDiff ℝ ∞ f) (hF : ∀ n, ContDiff ℝ ∞ (F n))
    (hu : TendstoUniformlyOn F f atTop I)
    (hd : TimeLimit I k (fun n => deriv (F n)) (deriv f)) : TimeLimit I (k+1) F f := by
  refine ⟨hf,hF,?_⟩
  rintro (_|j) hj
  · simpa using hu
  · simpa only [iteratedDeriv_succ'] using hd.conv j (Nat.le_of_succ_le_succ hj)

theorem TimeLimit.add (h : TimeLimit I k F f) (h' : TimeLimit I k G g) :
    TimeLimit I k (F+G) (f+g) := by
  refine ⟨h.smooth.add h'.smooth,fun n => (h.seq n).add (h'.seq n),?_⟩
  intro j hj
  have he {u v : ℝ → E} (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) :
      iteratedDeriv j (u+v) = iteratedDeriv j u + iteratedDeriv j v :=
    funext fun _ => iteratedDeriv_add (hu.of_le (by simp)).contDiffAt
      (hv.of_le (by simp)).contDiffAt
  simp_rw [Pi.add_apply,he h.smooth h'.smooth,fun n => he (h.seq n) (h'.seq n)]
  exact (h.conv j hj).add (h'.conv j hj)

theorem TimeLimit.cutoff (h : TimeLimit I k F f) {χ : ℝ → ℝ}
    (hc : ContDiff ℝ ∞ χ) (hI : IsCompact I) :
    TimeLimit I k (fun n => χ • F n) (χ • f) := by
  have base {f : ℝ → E} {F : ℕ → ℝ → E} {χ : ℝ → ℝ} {j : ℕ}
      (h : TimeLimit I j F f) (hc : ContDiff ℝ ∞ χ) : TendstoUniformlyOn (fun n => χ • F n) (χ • f) atTop I := by
    obtain ⟨C,hC⟩ := hI.exists_bound_of_continuousOn hc.continuous.continuousOn
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    have hp : 0 < |C| + 1 := by positivity
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp h.base (ε/(|C|+1))
      (div_pos hε hp)] with n hn
    intro t ht
    change dist (χ t • f t) (χ t • F n t) < ε
    rw [dist_smul₀]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      ((hC t ht).trans (by linarith [le_abs_self C] : C ≤ |C| + 1)) dist_nonneg)
      ((lt_div_iff₀' hp).mp (hn t ht))
  induction k generalizing f F χ with
  | zero =>
    refine ⟨hc.smul h.smooth,fun n => hc.smul (h.seq n),?_⟩
    intro j hj
    obtain rfl := Nat.eq_zero_of_le_zero hj
    simpa using base h hc
  | succ k ih =>
    refine TimeLimit.succ (hc.smul h.smooth) (fun n => hc.smul (h.seq n)) (base h hc) ?_
    have he {u : ℝ → E} (hu : ContDiff ℝ ∞ u) :
        deriv (χ • u) = χ • deriv u + deriv χ • u :=
      funext fun t => deriv_smul (hc.differentiable (by simp) t) (hu.differentiable (by simp) t)
    simp_rw [he h.smooth,fun n => he (h.seq n)]
    exact (ih h.diff hc).add
      (ih h.lower (smooth_deriv hc))

variable [CompleteSpace E]

theorem time_approx (hf : ContDiff ℝ ∞ f) (hm : ∀ t, f t ∈ M.topologicalClosure)
    (hab : a < b) (hz : f =ᶠ[𝓝 a] 0) (k : ℕ) :
    ∃ F, (∀ n : ℕ, Separated M univ (F n)) ∧ TimeLimit (Icc a b) k F f := by
  induction k generalizing f with
  | zero =>
    choose F hF h using fun n : ℕ => uniform_approx (I := Icc a b) isCompact_Icc hf.continuous
      hm (show 0 < (1:ℝ)/(n+1) by positivity)
    refine ⟨F,hF,hf,fun n => (hF n).smooth,?_⟩
    intro j hj
    obtain rfl := Nat.eq_zero_of_le_zero hj
    simp only [iteratedDeriv_zero]
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually
      (gt_mem_nhds hε)] with n hn
    exact fun t ht => (h n t ht).trans_lt hn
  | succ k ih =>
    have hd := smooth_deriv hf
    have hm' (t) : deriv f t ∈ M.topologicalClosure := by
      apply M.isClosed_topologicalClosure.mem_of_tendsto
        (hasDerivAt_iff_tendsto_slope.mp (hf.differentiable (by simp) t).hasDerivAt)
      exact Eventually.of_forall fun r => by
        rw [slope_def_module]
        exact M.topologicalClosure.smul_mem _ (M.topologicalClosure.sub_mem (hm r) (hm t))
    obtain ⟨G,hG,hh⟩ := ih hd hm' (by simpa using hz.deriv)
    let F := fun n t => ∫ s in a..t, G n s
    have hF (n) : Separated M univ (F n) := (hG n).primitive a
    refine ⟨F,hF,TimeLimit.succ hf (fun n => (hF n).smooth) ?_ ?_⟩
    · apply Metric.tendstoUniformlyOn_iff.mpr
      intro ε hε
      have hp : 0 < b-a := sub_pos.mpr hab
      let δ := ε/2/(b-a)
      have hδ : 0 < δ := by unfold δ; positivity
      filter_upwards [Metric.tendstoUniformlyOn_iff.mp hh.base δ hδ] with n hn
      intro t ht
      have he : (∫ s in a..t, deriv f s) = f t := by
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun x _ => (hf.differentiable (by simp) x).hasDerivAt)
          (hd.continuous.intervalIntegrable a t),hz.eq_of_nhds,Pi.zero_apply,sub_zero]
      change dist (f t) (∫ s in a..t, G n s) < ε
      rw [dist_eq_norm,← he,← intervalIntegral.integral_sub
        (hd.continuous.intervalIntegrable a t) ((hh.seq n).continuous.intervalIntegrable a t)]
      refine lt_of_le_of_lt (intervalIntegral.norm_integral_le_of_norm_le_const
        (C := δ) ?_) ?_
      · rw [uIoc_of_le ht.1]
        intro s hs
        rw [← dist_eq_norm]
        exact (hn s ⟨hs.1.le,hs.2.trans ht.2⟩).le
      · rw [abs_of_nonneg (sub_nonneg.mpr ht.1)]
        refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left
          (sub_le_sub_right ht.2 a) hδ.le) ?_
        unfold δ
        rw [div_mul_cancel₀ _ hp.ne']
        exact half_lt_self hε
    · have he : (fun n => deriv (F n)) = G := funext fun n =>
        (primitive_smooth (hh.seq n) a).2
      rw [he]
      exact hh

theorem time_approx_compact (hf : ContDiff ℝ ∞ f) (hm : ∀ t, f t ∈ M.topologicalClosure)
    (hab : a < b) (hs : tsupport f ⊆ Ioo a b) (k : ℕ) :
    ∃ F, (∀ n : ℕ, Separated M (Ioo a b) (F n)) ∧ TimeLimit (Icc a b) k F f := by
  have hc := isCompact_Icc.of_isClosed_subset (isClosed_tsupport _)
    (hs.trans Ioo_subset_Icc_self)
  obtain ⟨χ,_,hχ,_,hsχ,_,_,hw,h1⟩ := smooth_plateau hc isOpen_Ioo hs
  have he : χ • f = f := by
    funext t
    change χ t • f t = f t
    by_cases ht : t ∈ tsupport f
    · rw [h1 t (hw ht),one_smul]
    · rw [image_eq_zero_of_notMem_tsupport ht,smul_zero]
  obtain ⟨G,hG,hl⟩ := time_approx hf hm hab
    (notMem_tsupport_iff_eventuallyEq.mp fun h => (hs h).1.false)
    k
  have h := hl.cutoff hχ isCompact_Icc
  rw [he] at h
  exact ⟨_,fun n => (hG n).cutoff hχ hsχ,h⟩

end NavierStokes.Synthesis
