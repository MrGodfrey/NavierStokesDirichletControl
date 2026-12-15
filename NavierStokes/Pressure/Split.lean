module

public import NavierStokes.Pressure.Multiply
public import NavierStokes.Equations.Restrict

/-!
# Splitting a solenoidal test across a time gap

A test identically zero near the joining time belongs to the sum of the
two test spaces. The construction commutes with spatial divergence.
Only the distributional equations within the two open intervals are used.
-/

@[expose] public section

namespace NavierStokes.Pressure
noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff Topology Distributions

variable {d : ℕ} {D : Domain d} {a b c s e : ℝ} {χ : ℝ → ℝ}

theorem split_cutoff (hχ : ContDiff ℝ ∞ χ) (hz : χ =ᶠ[𝓝 c] 0) :
    ∃ L R : ℝ → ℝ, ContDiff ℝ ∞ L ∧ ContDiff ℝ ∞ R ∧
      (∀ t, L t + R t = χ t) ∧
      (∀ t, c ≤ t → L =ᶠ[𝓝 t] 0) ∧ (∀ t, t ≤ c → R =ᶠ[𝓝 t] 0) := by
  let L := fun t => if t < c then χ t else 0
  have hL (t : ℝ) (ht : c ≤ t) : L =ᶠ[𝓝 t] 0 := by
    rcases ht.eq_or_lt with rfl | h
    · filter_upwards [hz] with r hr
      simp only [L,hr,Pi.zero_apply,ite_self]
    · filter_upwards [eventually_gt_nhds h] with r hr
      exact ite_eq_right (not_lt.mpr hr.le)
  have hl (t : ℝ) (ht : t < c) : L =ᶠ[𝓝 t] χ := by
    filter_upwards [eventually_lt_nhds ht] with r hr
    exact ite_eq_left hr
  have hd : ContDiff ℝ ∞ L := by
    rw [contDiff_iff_contDiffAt]
    intro t
    rcases lt_or_ge t c with ht | ht
    · exact hχ.contDiffAt.congr_of_eventuallyEq (hl t ht)
    · exact contDiffAt_const.congr_of_eventuallyEq (hL t ht)
  refine ⟨L,χ - L,hd,hχ.sub hd,fun t => add_sub_cancel _ _,hL,?_⟩
  intro t ht
  rcases ht.eq_or_lt with rfl | h
  · filter_upwards [hz,hL t le_rfl] with r hr hr'
    simp only [Pi.sub_apply,hr,hr',sub_self,Pi.zero_apply]
  · filter_upwards [hl t h] with r hr
    simp only [Pi.sub_apply,hr,sub_self,Pi.zero_apply]

theorem scale_support (hχ : ContDiff ℝ ∞ χ) (φ : D.Test a b)
    {z : SpaceTime d} (hz : z ∈ tsupport (scale hχ φ)) :
    z ∈ D.cylinder a b ∧ ¬χ =ᶠ[𝓝 z.1] 0 := by
  constructor
  · apply φ.tsupport_subset
    by_contra h
    refine notMem_tsupport_iff_eventuallyEq.mpr ?_ hz
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp h] with x hx
    simp only [scale_apply,hx,Pi.zero_apply,zero_mul]
  · intro h
    refine notMem_tsupport_iff_eventuallyEq.mpr ?_ hz
    filter_upwards [h.comp_tendsto (continuous_fst.tendsto z)] with x hx
    change χ x.1 = 0 at hx
    simp only [scale_apply,hx,mul_zero,Pi.zero_apply]

variable {u : D.Path} {f : Force d}

theorem vanishes_local (hu : MemLp u 2 (timeMeasure a b)) (hf : Continuous f)
    (ha : a ≤ s) (hb : e ≤ b) {p : D.Pressure s e} (hp : Domain.Momentum u f p)
    (X : Fin d → D.Test a b) (hx : divTest X = 0)
    (hs : ∀ i, tsupport (X i) ⊆ D.cylinder s e) :
    ∑ i, residual i hu hf (X i) = 0 := by
  let Y : Fin d → D.Test s e :=
    fun i => ⟨X i,(X i).contDiff,(X i).hasCompactSupport,hs i⟩
  have he (i : Fin d) : D.includeTest ha hb (Y i) = X i := by
    apply TestFunction.ext
    intro z
    rw [D.includeTest_coe]
    rfl
  have hy : divTest Y = 0 := by
    have hi : D.includeTest ha hb (divTest Y) = 0 := by
      simp only [divTest,map_sum,D.includeTest_dx,he]
      exact hx
    apply TestFunction.ext
    intro z
    rw [← D.includeTest_coe ha hb,hi]
    rfl
  have hr (i : Fin d) : residual i hu hf (X i) = p (Domain.dx i (Y i)) := by
    rw [residual_apply, ← (hp i (Y i)).2.2, ← he i, Domain.tested_includeTest]
    have hz (t : ℝ) (ht : t ∉ Ioo s e) :
        (∫ x, Domain.tested u f i (Y i) t x ∂D.bulk) = 0 := by
      simp only [Domain.tested_zero_outside ht,integral_zero]
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero
      (s := Ioo a b) fun t ht => hz t (fun h => ht (Ioo_subset_Ioo ha hb h))).trans
      (setIntegral_eq_integral_of_forall_compl_eq_zero hz).symm
  simp only [hr, ← map_sum]
  change p (divTest Y) = 0
  rw [hy,map_zero]

theorem vanishes_split (hu : MemLp u 2 (timeMeasure a b)) (hf : Continuous f)
    (hac : a ≤ c) (hcb : c ≤ b) {p : D.Pressure a c} {q : D.Pressure c b}
    (hp : Domain.Momentum u f p) (hq : Domain.Momentum u f q)
    (X : Fin d → D.Test a b) (hx : divTest X = 0)
    (hχ : ContDiff ℝ ∞ χ) (hz : χ =ᶠ[𝓝 c] 0) :
    ∑ i, residual i hu hf (scale hχ (X i)) = 0 := by
  obtain ⟨L,R,hl,hr,he,hL,hR⟩ := split_cutoff hχ hz
  have hs (i : Fin d) : scale hχ (X i) = scale hl (X i) + scale hr (X i) := by
    apply TestFunction.ext
    intro z
    change _ = scale hl (X i) z + scale hr (X i) z
    rw [scale_apply,scale_apply,scale_apply, ← mul_add, he]
  have hv := vanishes_local hu hf le_rfl hcb hp (fun i => scale hl (X i))
    (by rw [scale_div,hx,map_zero]) (fun i z hz => by
      obtain ⟨⟨⟨ha,_⟩,h⟩,hn⟩ := scale_support hl (X i) hz
      exact ⟨⟨ha,lt_of_not_ge (fun ht => hn (hL _ ht))⟩,h⟩)
  have hw := vanishes_local hu hf hac le_rfl hq (fun i => scale hr (X i))
    (by rw [scale_div,hx,map_zero]) (fun i z hz => by
      obtain ⟨⟨⟨_,hb⟩,h⟩,hn⟩ := scale_support hr (X i) hz
      exact ⟨⟨lt_of_not_ge (fun ht => hn (hR _ ht)),hb⟩,h⟩)
  simp only [hs,map_add,Finset.sum_add_distrib,hv,hw,add_zero]

end
end NavierStokes.Pressure
