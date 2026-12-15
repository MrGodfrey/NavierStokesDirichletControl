module

public import NavierStokes.Energy.GalerkinStage
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Time regularity and integrated energy identity at each spectral stage

The squared mass norm is absolutely continuous. Integrating its a.e.
derivative keeps the viscous dissipation separate and works on every
subinterval. The time derivative is square integrable for square integrable
forcing, with no uniform-in-stage differentiability claimed here.
-/

@[expose] public section

open Set MeasureTheory
open scoped RealInnerProductSpace

namespace NavierStokes.Energy.Galerkin

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {a b ν : ℝ} {x₀ : E} {P : Dynamics E} {f u : ℝ → E}

theorem SolvesAE.deriv_L2 (h : SolvesAE (fun t x => P.field t x + f t) a b x₀ u)
    (hp : P.Regular a b) (hf : MemLp f 2 (volume.restrict (Icc a b))) :
    MemLp (_root_.deriv u) 2 (volume.restrict (Icc a b)) := by
  have hu := h.ac.continuousOn.mono Icc_subset_uIcc
  have hc := hp.path hu
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  have hmem : MemLp (fun t => P.field t (u t)) 2 (volume.restrict (Icc a b)) :=
    MemLp.of_bound (hc.aestronglyMeasurable measurableSet_Icc) M
      ((ae_restrict_iff' measurableSet_Icc).mpr (Filter.Eventually.of_forall hM))
  refine (hmem.add hf).ae_eq ((ae_restrict_iff' measurableSet_Icc).mpr ?_)
  filter_upwards [h.deriv] with t ht hmem
  exact (ht (Icc_subset_uIcc hmem)).deriv.symm

omit [InnerProductSpace ℝ E] in
/-- Absolute continuity and the a.e. energy derivative suffice for the
integrated balance. No integrability premise on the work is required. -/
theorem integrated_balance (hu : AbsolutelyContinuousOnInterval u a b)
    {work loss : ℝ → ℝ} (hl : ContinuousOn loss (Icc a b))
    (hd : ∀ᵐ t, t ∈ Icc a b → HasDerivAt (fun s => ‖u s‖ ^ 2)
      (2 * (work t - ν * loss t)) t)
    {c d : ℝ} (hc : c ∈ Icc a b) (hd' : d ∈ Icc a b) :
    IntervalIntegrable work volume c d ∧
      ‖u d‖ ^ 2 + 2 * ν * (∫ s in c..d, loss s) =
        ‖u c‖ ^ 2 + 2 * (∫ s in c..d, work s) := by
  let energy := fun t => ‖u t‖ ^ 2
  have hsub := uIcc_subset_Icc hc hd'
  have hn := lipschitzWith_one_norm.comp_absolutelyContinuousOnInterval
    (hu.mono (hsub.trans Icc_subset_uIcc))
  have he : AbsolutelyContinuousOnInterval energy c d := by
    simpa only [energy, sq, Function.comp_def, Pi.mul_def] using hn.mul hn
  have hi := he.intervalIntegrable_deriv
  have hl' := (hl.mono hsub).intervalIntegrable (μ := volume)
  have hder : ∀ᵐ t, t ∈ uIoc c d → deriv energy t = 2 * (work t - ν * loss t) := by
    filter_upwards [hd] with t ht hm
    exact (ht (hsub (uIoc_subset_uIcc hm))).deriv
  have hw : IntervalIntegrable work volume c d := by
    refine ((hi.const_mul (1 / 2)).add (hl'.const_mul ν)).congr_ae
      ((ae_restrict_iff' measurableSet_uIoc).mpr ?_)
    filter_upwards [hder] with t ht hm
    change 1 / 2 * deriv energy t + ν * loss t = work t
    rw [ht hm]
    ring
  refine ⟨hw, ?_⟩
  have heq := he.integral_deriv_eq_sub
  rw [intervalIntegral.integral_congr_ae hder, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub hw (hl'.const_mul ν), intervalIntegral.integral_const_mul] at heq
  dsimp only [energy] at heq
  linarith only [heq]

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {i : V →L[ℝ] H} (hc : IsCompactOperator i) (hi : Function.Injective i)
  {n : ℕ} {Q : Dynamics V} {g : ℝ → V} {y₀ : stageH i n} {v : ℝ → stageH i n}

theorem stage_deriv_L2 (hv : SolvesAE (forcedStage hc hi n Q ν g) a b y₀ v)
    (hq : Q.Regular a b) (hg : MemLp g 2 (volume.restrict (Icc a b))) :
    MemLp (deriv v) 2 (volume.restrict (Icc a b)) := by
  let := finite_stageH hc n
  let J := lift hc hi n
  exact SolvesAE.deriv_L2 hv ((hq.pull J).viscous ν (gram J))
    (hg.continuousLinearMap_comp (ContinuousLinearMap.adjoint J))

/-- Energy supplied by the continuous and integrable forces and the linear drift. -/
noncomputable def Dynamics.work (Q : Dynamics V) (g x : ℝ → V) (t : ℝ) : ℝ :=
  ⟪x t, Q.force t⟫ + ⟪x t, Q.linear t (x t)⟫ + ⟪x t, g t⟫

theorem stage_balance (hv : SolvesAE (forcedStage hc hi n Q ν g) a b y₀ v)
    (hQ : Q.Cancel a b) {c d : ℝ} (hc' : c ∈ Icc a b) (hd' : d ∈ Icc a b) :
    IntervalIntegrable (Q.work g (lift hc hi n ∘ v)) volume c d ∧
      ‖v d‖ ^ 2 + 2 * ν * (∫ s in c..d, ‖lift hc hi n (v s)‖ ^ 2) =
        ‖v c‖ ^ 2 + 2 * (∫ s in c..d, Q.work g (lift hc hi n ∘ v) s) := by
  have hcont := (lift hc hi n).continuous.comp_continuousOn
    (hv.ac.continuousOn.mono Icc_subset_uIcc)
  refine integrated_balance hv.ac (hcont.norm.pow 2) ?_ hc' hd'
  filter_upwards [stage_energy_ae hc hi hv hQ] with t ht hm
  simpa only [Dynamics.work, Function.comp_apply, Pi.pow_apply, sub_add_eq_add_sub] using ht hm

/-- A prefix estimate for any work bound after absorbing half the dissipation. -/
theorem stage_prefix {y : H}
    (hv : SolvesAE (forcedStage hc hi n Q ν g) a b (datum hc n y) v)
    (hQ : Q.Cancel a b) {t : ℝ} (ht : t ∈ Icc a b)
    {r : ℝ → ℝ} (hr : IntervalIntegrable r volume a t)
    (hw : ∀ᵐ s, s ∈ Icc a t → 2 * Q.work g (lift hc hi n ∘ v) s ≤
      ν * ‖lift hc hi n (v s)‖ ^ 2 + r s) :
    ‖v t‖ ^ 2 + ν * (∫ s in a..t, ‖lift hc hi n (v s)‖ ^ 2) ≤
      ‖y‖ ^ 2 + ∫ s in a..t, r s := by
  have ha := left_mem_Icc.mpr (ht.1.trans ht.2)
  obtain ⟨hwint, hbal⟩ := stage_balance hc hi hv hQ ha ht
  have hcont := (lift hc hi n).continuous.comp_continuousOn
    (hv.ac.continuousOn.mono Icc_subset_uIcc)
  have hl : IntervalIntegrable (fun s => ‖lift hc hi n (v s)‖ ^ 2) volume a t :=
    ContinuousOn.intervalIntegrable ((hcont.norm.pow 2).mono (uIcc_subset_Icc ha ht))
  have h := intervalIntegral.integral_mono_ae_restrict ht.1 (hwint.const_mul 2)
    ((hl.const_mul ν).add hr) ((ae_restrict_iff' measurableSet_Icc).mpr hw)
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add (hl.const_mul ν) hr,
    intervalIntegral.integral_const_mul] at h
  have h₀ : ‖v a‖ ≤ ‖y‖ := by
    rw [hv.initial]
    let := finite_stageH hc n
    exact (stageH i n).norm_starProjection_apply_le y
  linarith only [h, hbal, pow_le_pow_left₀ (norm_nonneg _) h₀ 2]

/-- With a dissipative linear drift the energy estimate depends only on the
initial mass and the combined square-integrable force. -/
theorem stage_dissipative_prefix {y : H}
    (hv : SolvesAE (forcedStage hc hi n Q ν g) a b (datum hc n y) v)
    (hQ : Q.Cancel a b) (hν : 0 < ν) (hlin : ∀ s ∈ Icc a b, ∀ x, ⟪x, Q.linear s x⟫ ≤ 0)
    (hf : MemLp (Q.force + g) 2 (volume.restrict (Icc a b))) {t : ℝ} (ht : t ∈ Icc a b) :
    ‖v t‖ ^ 2 + ν * (∫ s in a..t, ‖lift hc hi n (v s)‖ ^ 2) ≤
      ‖y‖ ^ 2 + (∫ s in a..t, ‖Q.force s + g s‖ ^ 2) / ν := by
  have hf' : MemLp (Q.force + g) (↑(2 : ℕ)) (volume.restrict (Icc a b)) := by simpa
  have hi' : IntegrableOn (fun s => ‖Q.force s + g s‖ ^ 2) (Icc a b) :=
    hf'.integrable_norm_pow (by decide)
  have hsub : Icc a t ⊆ Icc a b := Icc_subset_Icc le_rfl ht.2
  have hint := (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mpr
    (hi'.mono_set (Ioc_subset_Icc_self.trans hsub))
  rw [← intervalIntegral.integral_div]
  refine stage_prefix hc hi hv hQ ht (hint.div_const ν) (Filter.Eventually.of_forall ?_)
  intro s hs
  let x := lift hc hi n (v s)
  have hw := hlin s (hsub hs) x
  have hcauchy := real_inner_le_norm x (Q.force s + g s)
  rw [inner_add_right] at hcauchy
  have hy : 2 * ‖x‖ * ‖Q.force s + g s‖ ≤ ν * ‖x‖ ^ 2 + ‖Q.force s + g s‖ ^ 2 / ν := by
    rw [← sub_le_iff_le_add', le_div_iff₀ hν]
    nlinarith only [sq_nonneg (ν * ‖x‖ - ‖Q.force s + g s‖)]
  change 2 * (⟪x, Q.force s⟫ + ⟪x, Q.linear s x⟫ + ⟪x, g s⟫) ≤
    ν * ‖x‖ ^ 2 + ‖Q.force s + g s‖ ^ 2 / ν
  linarith only [hw, hcauchy, hy]

end NavierStokes.Energy.Galerkin
