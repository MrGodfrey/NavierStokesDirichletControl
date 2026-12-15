module

public import NavierStokes.Linear.Interior
public import NavierStokes.Equations.ShiftMeasure

/-! # Time translation and restriction of a linearized solution -/

@[expose] public section

open Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology NNReal
noncomputable section
namespace NavierStokes.Linear

open Domain Strong Stokes


variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {i : V →L[ℝ] H} {a b : ℝ}

variable {c e l M : ℝ} {x : V} {f g d : ℝ → H} {w : ℝ → V}
    {B : ℝ → V →L[ℝ] H}


omit [CompleteSpace V] [CompleteSpace H] in
theorem Solution.translate (c : ℝ) (h : Solution i (fun t => B (t+c)) 0 l x f w d) :
    Solution i B c (c+l) x (fun t => f (t-c)) (fun t => w (t-c)) (fun t => d (t-c)) := by
  have h₁ : ∀ t ∈ Icc c (c+l), t-c ∈ Icc 0 l := by
    intro t ht
    rw [TimeShift.mem_Icc,zero_add,add_comm l]
    exact ht
  have hd := TimeShift.memLp c h.strong.rate
  have he := TimeShift.ae c h.strong.equation
  rw [zero_add,add_comm l] at hd he
  refine ⟨by rw [sub_self,h.strong.initial],
    h.strong.continuous.comp (continuous_id.sub continuous_const).continuousOn h₁,hd,?_,?_⟩
  · intro t ht
    have hi : (∫ y in Ioc (0+c) (t-c+c), d (y-c)) = ∫ y in Ioc 0 (t-c), d y :=
      (TimeShift.preserves_Ioc c 0 (t-c)).integral_comp' d
    rw [zero_add,sub_add_cancel] at hi
    rw [hi,h.strong.primitive _ (h₁ t ht)]
  · filter_upwards [he] with t ht z
    simpa only [rhs,sub_add_cancel] using ht z

omit [CompleteSpace V] [CompleteSpace H] in
theorem Solution.replace_force (h : Solution i B a b x f w d)
    (he : f =ᵐ[timeMeasure a b] g) : Solution i B a b x g w d := by
  refine ⟨h.strong.initial,h.strong.continuous,h.strong.rate,h.strong.primitive,?_⟩
  filter_upwards [h.strong.equation,he] with t ht hfg z
  rw [rhs,← hfg]
  exact ht z

omit [CompleteSpace H] [InnerProductSpace ℝ H] in
theorem translated_norm (hf : MemLp f 2 (timeMeasure 0 l)) (c : ℝ) :
    ∃ hg : MemLp (fun t => f (t-c)) 2 (timeMeasure c (c+l)), ‖hg.toLp _‖ = ‖hf.toLp _‖ := by
  have hm := TimeShift.preserves_time c 0 l
  rw [zero_add,add_comm l] at hm
  refine ⟨hf.comp_measurePreserving hm,?_⟩
  rw [Lp.norm_toLp,Lp.norm_toLp]
  exact congrArg ENNReal.toReal (eLpNorm_comp_measurePreserving (p := 2) hf.aestronglyMeasurable hm)

omit [CompleteSpace H] [InnerProductSpace ℝ H] in
theorem padded_norm (hf : MemLp f 2 (timeMeasure c e)) (ha : a ≤ c) (hb : e ≤ b) :
    ∃ hg : MemLp ((Ioo c e).indicator f) 2 (timeMeasure a b), ‖hg.toLp _‖ = ‖hf.toLp _‖ := by
  have hs : (timeMeasure a b).restrict (Ioo c e) = timeMeasure c e :=
    Measure.restrict_restrict_of_subset (Ioo_subset_Ioo ha hb)
  have hg : MemLp ((Ioo c e).indicator f) 2 (timeMeasure a b) := by
    rwa [memLp_indicator_iff_restrict measurableSet_Ioo.nullMeasurableSet,hs]
  exact ⟨hg,by rw [Lp.norm_toLp,Lp.norm_toLp,
    eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_Ioo.nullMeasurableSet,hs]⟩

theorem padded_solution (hc : IsCompactOperator i) (hi : Function.Injective i)
    (hB : ContinuousOn B (Icc a b)) (ha : a ≤ c) (hce : c ≤ e) (hb : e ≤ b)
    {u : ℝ → V} {r : ℝ → H}
    (h : Solution i B a c x 0 u r) (hf : MemLp f 2 (timeMeasure c e))
    (k : Solution i B c e (u c) f w d) (hw : w e = 0) :
    ∃ y p, Solution i B a b x ((Ioo c e).indicator f) y p ∧
      EqOn y 0 (Icc e b) := by
  obtain ⟨hg,_⟩ := padded_norm hf ha hb
  obtain ⟨y,p,hy⟩ := solve hc hi hB hg (ha.trans (hce.trans hb)) x
  refine ⟨y,p,hy,?_⟩
  have h₁ : Solution i B a c x 0 y p := by
    have hh := hy.restrict le_rfl ha (hce.trans hb)
    rw [hy.strong.initial] at hh
    apply hh.replace_force
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact indicator_of_notMem (fun ht' : t ∈ Ioo c e => ht.2.not_ge ht'.1.le) _
  have he₁ : y c = u c := (h₁.unique hc hi
    (hB.mono (Icc_subset_Icc le_rfl (hce.trans hb))) MemLp.zero h ha).1
      (right_mem_Icc.mpr ha)
  have h₂ : Solution i B c e (u c) f y p := by
    have hh := hy.restrict ha hce hb
    rw [he₁] at hh
    apply hh.replace_force
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact indicator_of_mem ht _
  have he₂ : y e = w e := (h₂.unique hc hi
    (hB.mono (Icc_subset_Icc ha hb)) hf k hce).1 (right_mem_Icc.mpr hce)
  have h₃ : Solution i B e b 0 0 y p := by
    have hh := hy.restrict (ha.trans hce) hb le_rfl
    rw [he₂,hw] at hh
    apply hh.replace_force
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact indicator_of_notMem (fun ht' : t ∈ Ioo c e => ht.1.not_ge ht'.2.le) _
  exact (h₃.unique hc hi (hB.mono (Icc_subset_Icc (ha.trans hce) le_rfl))
    MemLp.zero (Solution.zero _ _ _ _) hb).1

end NavierStokes.Linear
