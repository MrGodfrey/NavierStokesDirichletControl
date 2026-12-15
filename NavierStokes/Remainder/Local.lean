module

public import NavierStokes.Remainder.Evolution
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Local solutions for uniformly bounded continuous drifts

The same linear Stokes operator acts on the fixed point data for
both the linear and quadratic parts of the equation.
-/

@[expose] public section

open Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology
noncomputable section

namespace NavierStokes.Remainder

open Stokes Strong
open Linear (response response_apply drift drift_ae drift_bound)

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {i : V →L[ℝ] H} {a b r M : ℝ} {x : V} {B : ℝ → V →L[ℝ] H}
    {N : V →L[ℝ] H →L[ℝ] H} {f : ℝ → H} {A : LinearFlow i a b}

omit [CompleteSpace V] [CompleteSpace H] in
theorem response_bound (A : LinearFlow i a b) (F : C(Icc a b,V →L[ℝ] H)) :
    ‖response A F‖ ≤ 2 * Real.sqrt (b-a) * ‖F‖ := by
  refine (response A F).opNorm_le_bound (by positivity) fun z => ?_
  obtain ⟨u,hu,hb⟩ := drift_bound A F z
  rw [response_apply,Prod.norm_def,norm_zero,max_eq_right (norm_nonneg _)]
  have he : drift A F z = u := by
    apply Lp.ext
    filter_upwards [drift_ae A F z,hu] with t ht ht' using ht.trans ht'.symm
  rwa [he]

def coefficient (hB : ContinuousOn B (Icc a b)) : C(Icc a b,V →L[ℝ] H) :=
  ⟨fun s => B s,hB.domRestrict⟩

theorem fixed_evolution (R : Response A N) (hB : ContinuousOn B (Icc a b))
    (hf : MemLp f 2 (timeMeasure a b)) {y : Data V H a b}
    (hy : y = (x,hf.toLp _) + response A (coefficient hB) y + R.B y y) :
    Evolution i N B a b x f (A.velocity y) (A.rate y) (A.elliptic y) := by
  let G := coefficient hB
  let z : Data V H a b := (x,hf.toLp _)
  have h₁ : y.1 = x := by
    have he : y.1 = x + 0 + 0 := congrArg Prod.fst hy
    simpa using he
  have h₂ : y.2 = z.2 + drift A G y + -(R.conv y y) := congrArg Prod.snd hy
  have hs := A.solution y
  refine ⟨hs.initial.trans h₁,hs.continuous,hs.rate,Lp.memLp _,?_,A.adjoint y,?_⟩
  · intro t ht
    rw [← h₁]
    exact hs.primitive t ht
  have he : A.rate y + A.elliptic y = z.2 + drift A G y - R.conv y y := by
    change A.rate y + (y.2-A.rate y) = _
    rw [add_sub_cancel,sub_eq_add_neg]
    exact h₂
  filter_upwards [Lp.coeFn_add (A.rate y) (A.elliptic y),
    Lp.coeFn_sub (z.2 + drift A G y) (R.conv y y),Lp.coeFn_add z.2 (drift A G y),
    drift_ae A G y,R.conv_eq y y,hf.coeFn_toLp,ae_restrict_mem measurableSet_Ioo]
    with t ht hu hv hm hc h0 hr
  rw [Pi.add_apply] at ht
  change z.2 t = f t at h0
  rw [← ht,he,hu,Pi.sub_apply,hv,Pi.add_apply,hm,hc,h0,path_apply _ _ (Ioo_subset_Icc_self hr)]
  rfl

theorem small_interval (h : Relative i N) (hr : 0 ≤ r) (M : ℝ) :
    ∃ T : ℝ, 0 < T ∧ ∀ {a b : ℝ} {A : LinearFlow i a b}
      (R : Response A N) (F : C(Icc a b,V →L[ℝ] H)), ‖F‖ ≤ M → b-a < T →
        ‖response A F‖ + 4*bnorm R.B*r ≤ 1/2 := by
  obtain ⟨U,hU,hu⟩ := h.small_time (show 0 ≤ 2*r by positivity)
  have hc : Continuous (fun t : ℝ => 2 * Real.sqrt t * M) :=
    (continuous_const.mul Real.continuous_sqrt).mul continuous_const
  have hm : 2 * Real.sqrt 0 * M < 1/4 := by norm_num
  obtain ⟨S,hS,hs⟩ := Metric.eventually_nhds_iff.mp ((hc.tendsto 0).eventually (gt_mem_nhds hm))
  refine ⟨min U S,lt_min hU hS,fun {a b A} R F hF hlen => ?_⟩
  obtain ⟨ht,ht'⟩ := lt_min_iff.mp hlen
  have hl : 2 * Real.sqrt (b-a) * M < 1/4 := hs (y := b-a) (by
    rwa [Real.dist_eq,sub_zero,abs_of_nonneg (sub_nonneg.mpr A.ordered)])
  have hp := (response_bound A F).trans (mul_le_mul_of_nonneg_left hF (by positivity))
  linarith only [hp,hl,hu R ht,norm_nonneg R.L]

theorem local_exists (hc : IsCompactOperator i) (hi : Function.Injective i)
    (h : Relative i N) (hr : 0 ≤ r) (hM : 0 ≤ M) :
    ∃ T : ℝ, 0 < T ∧ ∀ {a b : ℝ}, a ≤ b → b-a < T →
      ∀ {B : ℝ → V →L[ℝ] H}, ContinuousOn B (Icc a b) → (∀ t ∈ Icc a b, ‖B t‖ ≤ M) →
      ∀ (x : V) {f : ℝ → H} (hf : MemLp f 2 (timeMeasure a b)), ‖x‖ ≤ r → ‖hf.toLp _‖ ≤ r →
        ∃ w d g, Evolution i N B a b x f w d g := by
  obtain ⟨T,hT,ht⟩ := small_interval h hr M
  refine ⟨T,hT,fun {a b} hab hlen {B} hB hbound x {f} hf hx hg => ?_⟩
  let A := linearFlow hc hi hab
  obtain ⟨R⟩ := response_exists A N
  have hF : ‖coefficient hB‖ ≤ M :=
    (ContinuousMap.norm_le _ hM).mpr fun t => hbound _ t.property
  have hh := ht R (coefficient hB) hF hlen
  let z : Data V H a b := (x,hf.toLp _)
  have hz : ‖z‖ ≤ r := max_le hx hg
  obtain ⟨y,hy,_⟩ := Energy.small_linear_quadratic (response A (coefficient hB)) R.B
    (K := bnorm R.B) le_rfl hz hh
  exact ⟨_,_,_,fixed_evolution R hB hf hy⟩

end NavierStokes.Remainder
