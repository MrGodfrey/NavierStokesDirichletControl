module

public import NavierStokes.Stokes.Cauchy
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Tactic.Linarith

/-!
# The primitive of the mass derivative

The equation will be used against all form-domain tests on a common
set of full measure. Its time integral, in contrast, holds at every
point of the closed interval. We retain both facts in the limit.
-/

@[expose] public section

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology

noncomputable section

namespace NavierStokes.Stokes

open Energy Energy.Galerkin

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {i : V →L[ℝ] H} {a b t : ℝ} {x : V} {f : ℝ → H} {w : ℝ → V} {d : ℝ → H}

structure StrongSolution (i : V →L[ℝ] H) (a b : ℝ) (x : V)
    (f : ℝ → H) (w : ℝ → V) (d : ℝ → H) : Prop where
  initial : w a = x
  continuous : ContinuousOn w (Icc a b)
  rate : MemLp d 2 (timeMeasure a b)
  primitive : ∀ t ∈ Icc a b, i (w t) = i x + ∫ r in Ioc a t, d r
  equation : ∀ᵐ t ∂timeMeasure a b, ∀ z : V,
    ⟪z,w t⟫ + ⟪i z,d t⟫ = ⟪i z,f t⟫

variable [CompleteSpace H]

theorem Approximation.primitive (h : Approximation i a b x f w d) (ht : t ∈ Icc a b) :
    i (w t) = i x + ∫ r in Ioc a t, d r := by
  refine ext_inner_left ℝ fun z => ?_
  let L := (innerSL ℝ z).comp i
  have hac := L.lipschitzWith.comp_absolutelyContinuousOnInterval
    (h.ac.mono (uIcc_subset_uIcc_left (Icc_subset_uIcc ht)))
  have he := hac.integral_deriv_eq_sub
  have hm := timeMeasure_Ioc_le (show a ≤ a from le_rfl) ht.2
  have hd : ∀ᵐ r ∂volume.restrict (Ioc a t),
      deriv (L ∘ w) r = ⟪z,d r⟫ := by
    filter_upwards [ae_mono hm h.derivative] with r hr
    rw [(L.hasFDerivAt.comp_hasDerivAt r hr.1).deriv,← hr.2]
    rfl
  rw [intervalIntegral.integral_of_le ht.1,integral_congr_ae hd,
    integral_inner ((h.rate.mono_measure hm).integrable (by norm_num)),Function.comp_apply,
    Function.comp_apply,h.initial] at he
  rw [inner_add_right,he]
  exact (add_sub_cancel (L x) (L (w t))).symm

theorem Approximation.strong (h : Approximation i a b x f w d) :
    StrongSolution i a b x f w d :=
  ⟨h.initial,h.ac.continuousOn.mono Icc_subset_uIcc,h.rate,fun _ => h.primitive,h.equation⟩

variable {D : ℕ → ℝ → H} {g : Lp H 2 (timeMeasure a b)}

omit [CompleteSpace H] in
theorem weak_rate (hm : ∀ n, MemLp (D n) 2 (timeMeasure a b))
    (h : Tendsto (fun n => (hm n).toLp _) atTop (𝓝 g)) :
    WeakL2 (timeMeasure a b) atTop D g := by
  refine ⟨hm,Lp.memLp g,fun z hz => ?_⟩
  have he : (Lp.memLp g).toLp _ = g := Lp.ext (Lp.memLp g).coeFn_toLp
  have hl := (tendsto_const_nhds (x := hz.toLp _)).inner (𝕜 := ℝ) h
  rw [← he] at hl
  simpa only [inner_toLp_eq_integral] using hl

omit [CompleteSpace H] [InnerProductSpace ℝ H] in
theorem ae_rate (hm : ∀ n, MemLp (D n) 2 (timeMeasure a b))
    (h : Tendsto (fun n => (hm n).toLp _) atTop (𝓝 g)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ᵐ t ∂timeMeasure a b, Tendsto (fun n => D (φ n) t) atTop (𝓝 (g t)) := by
  obtain ⟨φ,hφ,he⟩ := (tendstoInMeasure_of_tendsto_Lp h).exists_seq_tendsto_ae
  refine ⟨φ,hφ,?_⟩
  filter_upwards [he, ae_all_iff.mpr (fun n => (hm (φ n)).coeFn_toLp)] with t ht ht'
  exact ht.congr ht'

theorem primitive_limit {W : ℕ → ℝ → V} {X : ℕ → V} {F : ℕ → ℝ → H}
    (hs : ∀ n, Approximation i a b (X n) (F n) (W n) (D n))
    (hx : Tendsto X atTop (𝓝 x)) (hw : TendstoUniformlyOn W w atTop (Icc a b))
    (hd : WeakL2 (timeMeasure a b) atTop D d) (ht : t ∈ Icc a b) :
    i (w t) = i x + ∫ r in Ioc a t, d r := by
  refine ext_inner_left ℝ fun z => ?_
  have hz := hd.interval (show a ≤ a from le_rfl) ht.2
  have hl := hz.test (fun _ => z) (memLp_const _)
  have hleft := (tendsto_const_nhds (x := z)).inner (𝕜 := ℝ)
    ((i.continuous.tendsto _).comp (hw.tendsto_at ht))
  have hright := ((tendsto_const_nhds (x := z)).inner (𝕜 := ℝ)
    ((i.continuous.tendsto _).comp hx)).add hl
  rw [inner_add_right,← integral_inner (hz.limit.integrable (by norm_num))]
  refine tendsto_nhds_unique (hleft.congr (f₂ := fun n =>
    ⟪z,i (X n)⟫ + ∫ r in Ioc a t, ⟪z,D n r⟫) ?_) hright
  intro n
  rw [Function.comp_apply,(hs n).primitive ht,inner_add_right,
    integral_inner ((hz.mem n).integrable (by norm_num))]

end NavierStokes.Stokes
