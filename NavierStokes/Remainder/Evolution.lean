module

public import NavierStokes.Linear.Response
public import NavierStokes.Strong.Local
public import NavierStokes.Equations.JoinPath
public import NavierStokes.Equations.Restrict

/-!
# Strong evolution with a linear drift and a quadratic convection term

The ambient space may include gradients. The elliptic variable retains
the full right hand side of the form equation minus the time derivative.
-/

@[expose] public section

open Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology
noncomputable section

namespace NavierStokes.Remainder

open Stokes Strong

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {i : V →L[ℝ] H} {a b s t : ℝ} {x : V} {B : ℝ → V →L[ℝ] H}
    {N : V →L[ℝ] H →L[ℝ] H} {w : ℝ → V} {d g f : ℝ → H}

structure Evolution (i : V →L[ℝ] H) (N : V →L[ℝ] H →L[ℝ] H)
    (B : ℝ → V →L[ℝ] H) (a b : ℝ) (x : V)
    (f : ℝ → H) (w : ℝ → V) (d g : ℝ → H) : Prop where
  initial : w a = x
  continuous : ContinuousOn w (Icc a b)
  rate : MemLp d 2 (timeMeasure a b)
  elliptic : MemLp g 2 (timeMeasure a b)
  primitive : ∀ t ∈ Icc a b, i (w t) = i x + ∫ s in Ioc a t, d s
  adjoint : ∀ᵐ t ∂timeMeasure a b, ContinuousLinearMap.adjoint i (g t) = w t
  equation : ∀ᵐ t ∂timeMeasure a b, d t + g t = f t + B t (w t) - N (w t) (g t)

namespace Evolution

theorem stokes (h : Evolution i N B a b x f w d g) :
    StrongSolution i a b x (d+g) w d := by
  refine ⟨h.initial,h.continuous,h.rate,h.primitive,?_⟩
  filter_upwards [h.adjoint] with t ht z
  rw [Pi.add_apply,inner_add_right,← ht,ContinuousLinearMap.adjoint_inner_right,add_comm]

theorem restrict (h : Evolution i N B a b x f w d g) (ha : a ≤ s) (hst : s ≤ t) (hb : t ≤ b) :
    Evolution i N B s t (w s) f w d g := by
  have hs := h.stokes.restrict ha hst hb
  have hm := timeMeasure_mono ha hb
  exact ⟨rfl,hs.continuous,hs.rate,h.elliptic.mono_measure hm,hs.primitive,ae_mono hm h.adjoint,
    ae_mono hm h.equation⟩

theorem of_solution (h : Strong.Solution i N a b x f w d g) :
    Evolution i N (fun _ => i) a b x f w d g :=
  ⟨h.initial,h.continuous,h.rate,h.elliptic,h.primitive,h.adjoint,h.equation⟩

theorem to_solution (h : Evolution i N (fun _ => i) a b x f w d g) :
    Strong.Solution i N a b x f w d g :=
  ⟨h.initial,h.continuous,h.rate,h.elliptic,h.primitive,h.adjoint,h.equation⟩

variable {c : ℝ} {u : ℝ → V} {e g' : ℝ → H}

private theorem split_primitive {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {d e : ℝ → E} (hac : a ≤ c) (hct : c ≤ t) (htb : t ≤ b)
    (hp : Integrable d (timeMeasure a c)) (hq : Integrable e (timeMeasure c b)) :
    (∫ r in Ioc a t, joinPath c d e r) =
      (∫ r in Ioc a c, d r) + ∫ r in Ioc c t, e r := by
  have hi := (integrableOn_Ioc_iff_integrableOn_Ioo (f := d)).mpr hp
  have hj := (integrableOn_Ioc_iff_integrableOn_Ioo (f := e)).mpr hq
  have hl : IntegrableOn (joinPath c d e) (Ioc a c) :=
    hi.congr_fun (fun _ hr => (joinPath_left hr.2).symm) measurableSet_Ioc
  have hr : IntegrableOn (joinPath c d e) (Ioc c t) :=
    (hj.mono_set (Ioc_subset_Ioc_right htb)).congr_fun
      (fun _ hr => (joinPath_right hr.1).symm) measurableSet_Ioc
  rw [← Ioc_union_Ioc_eq_Ioc hac hct,setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl)
    measurableSet_Ioc hl hr]
  exact congrArg₂ (· + ·) (setIntegral_congr_fun measurableSet_Ioc fun _ ht => joinPath_left ht.2)
    (setIntegral_congr_fun measurableSet_Ioc fun _ ht => joinPath_right ht.1)

theorem join (h : Evolution i N B a c x f w d g)
    (k : Evolution i N B c b (w c) f u e g') (hac : a ≤ c) (hcb : c ≤ b) :
    Evolution i N B a b x f (joinPath c w u) (joinPath c d e) (joinPath c g g') := by
  refine ⟨(joinPath_left hac).trans h.initial,
    joinPath_continuousOn hac hcb h.continuous k.continuous k.initial.symm,
    joinPath_memLp hac hcb h.rate k.rate,joinPath_memLp hac hcb h.elliptic k.elliptic,
    fun t ht => ?_,?_,?_⟩
  · rcases le_total t c with htc | hct
    · rw [joinPath_left htc,h.primitive t ⟨ht.1,htc⟩]
      exact congrArg (i x + ·) (setIntegral_congr_fun measurableSet_Ioc
        (fun _ hr => (joinPath_left (hr.2.trans htc)).symm))
    · rw [joinPath_right_eq k.initial.symm hct,
        split_primitive hac hct ht.2 (h.rate.integrable (by norm_num)) (k.rate.integrable (by norm_num)),
        k.primitive t ⟨hct,ht.2⟩,h.primitive c (right_mem_Icc.mpr hac),add_assoc]
  · apply ae_join hac hcb
    · filter_upwards [h.adjoint,ae_restrict_mem measurableSet_Ioo] with t ht hm
      simpa only [joinPath_left hm.2.le] using ht
    · filter_upwards [k.adjoint,ae_restrict_mem measurableSet_Ioo] with t ht hm
      simpa only [joinPath_right hm.1] using ht
  · apply ae_join hac hcb
    · filter_upwards [h.equation,ae_restrict_mem measurableSet_Ioo] with t ht hm
      simpa only [joinPath_left hm.2.le] using ht
    · filter_upwards [k.equation,ae_restrict_mem measurableSet_Ioo] with t ht hm
      simpa only [joinPath_right hm.1] using ht

end Evolution

end NavierStokes.Remainder
