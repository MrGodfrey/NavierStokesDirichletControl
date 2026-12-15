module

public import NavierStokes.Energy.WeakPrimitive
public import NavierStokes.Energy.InitialReturn
public import NavierStokes.Energy.NonlinearLimit
public import NavierStokes.Pressure.Separated
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.Linarith

/-!
# Fixed solenoidal tests in the energy space

The velocity is only represented by a graph path almost everywhere.
The endpoint terms are read from the given weakly continuous path.
Both terms of the spatial operator are integrable as V' functions and
can be paired with a test after integration.
-/

@[expose] public section

open Set Filter MeasureTheory
open scoped Topology RealInnerProductSpace InnerProductSpace
noncomputable section

namespace NavierStokes.Domain

variable {d : ℕ} (D : Domain d) (hd : d = 2 ∨ d = 3)

/-- The viscous operator with values in the dual of V. -/
def dirichletDual : D.VGraph →L[ℝ] D.VDual :=
  let A : D.VGraph →L[ℝ] D.VDual := (InnerProductSpace.toDual ℝ D.VGraph).toContinuousLinearEquiv.toContinuousLinearMap
  A - A ∘L (D.VAdjoint ∘L D.VEmbed)

theorem dirichletDual_apply (z w : D.VGraph) :
    D.dirichletDual z w = ⟪w.val.snd,z.val.snd⟫ := by
  change ⟪z,w⟫ - D.load (D.VEmbed z) w = _
  rw [D.VGraph_inner,D.load_apply,add_sub_cancel_left,real_inner_comm]

def rateDual (z : D.VGraph) : D.VDual := D.dirichletDual z + D.trilinear hd z z

theorem rateDual_apply (z w : D.VGraph) : D.rateDual hd z w = D.testedRate hd w z := by
  rw [rateDual,add_apply,D.dirichletDual_apply,testedRate]

variable {a b t : ℝ} {v : ℝ → D.VGraph} {u : D.Path} {x : D.Velocity}

private theorem rate_sum_mem {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {μ : Measure ℝ} [IsFiniteMeasure μ] (A : X →L[ℝ] StrongDual ℝ X)
    {v : ℝ → X} {f : ℝ → StrongDual ℝ X}
    (hv : MemLp v 2 μ) (hf : MemLp f 1 μ) :
    MemLp (fun t => A (v t) + f t) 1 μ :=
  ((hv.continuousLinearMap_comp A).mono_exponent (by norm_num)).add hf

theorem rateDual_memLp (hv : MemLp v 2 (timeMeasure a b)) :
    MemLp (fun t => D.rateDual hd (v t)) 1 (timeMeasure a b) :=
  rate_sum_mem D.dirichletDual hv (D.trilinear_path_memLp hd hv hv)

private theorem int_test {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] {F : ℝ → StrongDual ℝ X} {μ : Measure ℝ} (h : MemLp F 1 μ) (w : X) :
    Integrable (fun t => F t w) μ ∧ (∫ t, F t ∂μ) w = ∫ t, F t w ∂μ := by
  have hi := memLp_one_iff_integrable.mp h
  exact ⟨(ContinuousLinearMap.apply ℝ ℝ w).integrable_comp hi,
    ContinuousLinearMap.integral_apply hi w⟩

theorem testedRate_integrable (hv : MemLp v 2 (timeMeasure a b)) (w : D.VGraph) :
    Integrable (fun t => D.testedRate hd w (v t)) (timeMeasure a b) := by
  simp only [← D.rateDual_apply]
  exact (int_test (D.rateDual_memLp hd hv) w).1

theorem rateDual_integral (hv : MemLp v 2 (timeMeasure a b)) (ht : t ≤ b) (w : D.VGraph) :
    (∫ r in Ioo a t, D.rateDual hd (v r)) w =
      (∫ r in Ioo a t, D.testedRate hd w (v r)) := by
  simp only [← D.rateDual_apply]
  exact (int_test ((D.rateDual_memLp hd hv).mono_measure (timeMeasure_mono le_rfl ht)) w).2

variable {D}

theorem LerayHopf.integrated_smooth (hu : D.LerayHopf x 0 u a b) (hab : a < b)
    (hv : MemLp v 2 (timeMeasure a b)) (he : ∀ᵐ t ∂timeMeasure a b, D.VEmbed (v t) = u t)
    (w : D.VGraph) (hw : D.VEmbed w ∈ D.smoothSolenoidal) (ht : t ∈ Icc a b) :
    ⟪u t,D.VEmbed w⟫ + (∫ r in Ioo a t, D.rateDual hd (v r)) w = ⟪x,D.VEmbed w⟫ := by
  obtain ⟨_,hmem,_⟩ := hu.energy
  rw [D.rateDual_integral hd hv ht.2,← hu.initial]
  exact Energy.integrated_weak hab (hu.weak (D.VEmbed w)) (D.testedRate_integrable hd hv w)
    (fun χ hχ hc hs => Pressure.separated_zero hd w hw χ hχ hc hs hmem.1 he hu.momentum)
    t ht

theorem LerayHopf.integrated_test (hu : D.LerayHopf x 0 u a b) (hab : a < b)
    (hv : MemLp v 2 (timeMeasure a b)) (he : ∀ᵐ t ∂timeMeasure a b, D.VEmbed (v t) = u t)
    (w : D.VGraph) (hw : w ∈ closure {z : D.VGraph | D.VEmbed z ∈ D.smoothSolenoidal})
    (ht : t ∈ Icc a b) :
    ⟪u t,D.VEmbed w⟫ + (∫ r in Ioo a t, D.testedRate hd w (v r)) = ⟪x,D.VEmbed w⟫ := by
  rw [← D.rateDual_integral hd hv ht.2]
  let F := ∫ r in Ioo a t, D.rateDual hd (v r)
  have hcont (y : D.Velocity) : Continuous (fun z => ⟪y,D.VEmbed z⟫) :=
    continuous_const.inner D.VEmbed.continuous
  have hclosed : IsClosed {z : D.VGraph | ⟪u t,D.VEmbed z⟫ + F z = ⟪x,D.VEmbed z⟫} :=
    isClosed_eq ((hcont _).add F.continuous) (hcont _)
  exact closure_minimal (fun z hz => hu.integrated_smooth hd hab hv he z hz ht) hclosed hw

theorem LerayHopf.tests_initial {y : D.VGraph} (hu : D.LerayHopf (D.VEmbed y) 0 u 0 b)
    (hb : 0 < b) (hv : MemLp v 2 (timeMeasure 0 b))
    (he : ∀ᵐ t ∂timeMeasure 0 b, D.VEmbed (v t) = u t)
    (hy : y ∈ closure {z : D.VGraph | D.VEmbed z ∈ D.smoothSolenoidal}) :
    D.TestsInitial hd u v y b := by
  refine ⟨D.testedRate_integrable hd hv y,fun t ht => ?_⟩
  rw [hu.integrated_test hd hb hv he y hy ht,real_inner_self_eq_norm_sq]

include hd in
theorem LerayHopf.initial_return {y : D.VGraph} (hu : D.LerayHopf (D.VEmbed y) 0 u 0 b)
    (hb : 0 < b) (hy : y ∈ closure {z : D.VGraph | D.VEmbed z ∈ D.smoothSolenoidal})
    {L ε : ℝ} (hL : 0 < L) (hε : 0 < ε) :
    ∃ t ∈ Ioo 0 L, t < b ∧ D.SmallH1 (u t - D.VEmbed y) ε := by
  obtain ⟨v,hv,he⟩ := hu.exists_graph
  exact (hu.tests_initial hd hb hv he hy).early_return hu he hb hL hε

include hd in
theorem LocalFreeOnV.recover (free : D.LocalFreeOnV)
    (hdense : ∀ w : D.VGraph, w ∈ closure {z : D.VGraph | D.VEmbed z ∈ D.smoothSolenoidal}) :
    D.InitialH1Recovery := by
  intro y hy L ε hL hε
  obtain ⟨w,rfl⟩ := (D.range_VEmbed.symm ▸ hy : y ∈ range D.VEmbed)
  obtain ⟨b,hb,v,hv,he⟩ := free _ hy
  have h : D.LerayHopf (D.VEmbed w) 0 v 0 b := by
    rw [← he]
    exact hv
  obtain ⟨t,ht,htb,hs⟩ := h.initial_return hd hb (hdense w) hL hε
  refine ⟨t,ht,v,?_,he,hs⟩
  exact (show D.LerayHopf (v 0) 0 v 0 b from hv).shorten htb.le

end NavierStokes.Domain
