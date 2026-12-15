module

public import NavierStokes.BoundaryDirection.WallWeak

@[expose] public section

open Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace NavierStokes.Linear.Boundary

open Domain Strong BoundaryDirection Pressure Stress NormalWave
open Remainder (bodyJet bodyJet_rep)
variable {d : ℕ} [NeZero d] {D : Domain d} {a b t h S J T : ℝ}
  {G : Background d} {z : D.gradientGraph (Point d)} {v e : D.Path}
  {P : ℝ → Point d → ℝ} {K Γ : Set (Point d)} {x : D.VGraph} {m : ℕ}


variable (L : NormalStep D G a h x K m J T)

theorem NormalStep.total_trace (hg : ∀ y ∈ frontier D.carrier, G.slice t y = 0) :
    ⇑(D.traceMap _ (L.total t)) =ᵐ[D.surface] fun y => L.g (t,y) • D.normal y := by
  obtain ⟨r,hr,he⟩ := L.trace t
  rw [total,Pi.add_apply,map_add,(hasTrace_iff_traceMap (L.z t)).mp hr]
  filter_upwards [Lp.coeFn_add (D.traceMap _ (bodyJet D G t)) r,
    traceMap_of_represents (z := bodyJet D G t) (bodyJet_rep D G t),he,D.ae_boundary]
    with y hy hv hr' hm
  rw [hy,Pi.add_apply,hv,hg y hm,zero_add,hr']

theorem NormalStep.total_scalar (hg : ∀ y ∈ frontier D.carrier, G.slice t y = 0) :
    ⇑(D.componentWall (D.traceMap _ (L.total t))) =ᵐ[D.surface] fun y => L.g (t,y) := by
  filter_upwards [D.componentWall_ae (D.traceMap _ (L.total t)),L.total_trace hg,D.ae_boundary]
    with y hy ht hm
  rw [hy,ht,real_inner_smul_left,real_inner_self_eq_norm_sq,D.normal_unit hm,one_pow,mul_one]

theorem NormalStep.total_graph (hG : D.SmoothSolenoidal (G.slice t))
    (hg : ∀ y ∈ frontier D.carrier, G.slice t y = 0)
    (hk : K ∩ frontier D.carrier ⊆ Γ) : L.total t ∈ D.NormalGraph Γ := by
  refine (D.mem_NormalGraph_trace Γ _).mpr ⟨L.total_div hG,?_,?_⟩
  · apply Lp.ext
    filter_upwards [D.normalWall_ae (D.componentWall (D.traceMap _ (L.total t))),
      L.total_scalar hg,L.total_trace hg] with y hy he hs
    rw [hy,he,hs]
  filter_upwards [L.total_scalar hg,D.ae_boundary] with y hy hm hn
  rw [hy]
  exact image_eq_zero_of_notMem_tsupport (fun hz => hn (hk ⟨(L.control.2.2 hz).2,hm⟩))


set_option maxHeartbeats 500000 in
theorem NormalStep.wallEquation (hd : d=2 ∨ d=3) (hh : 0 < h)
    (hG : ∀ t ∈ Icc a (a+h), D.SmoothSolenoidal (G.slice t))
    (hwall : ∀ t ∈ Icc a (a+h), ∀ y ∈ frontier D.carrier, G.slice t y = 0)
    (hp : ContDiff ℝ ∞ P.uncurry)
    (he : ∀ t ∈ Icc a (a+h), ∀ y ∈ D.carrier, D.pointNS G.slice P t y = 0)
    (hv : ∀ t ∈ Icc a (a+h), ⇑(v t) =ᵐ[D.bulk] G.slice t)
    (hk : K ∩ frontier D.carrier ⊆ Γ) :
    Iteration.wallEquation D Γ a (a+h) (v a + D.VEmbed x) L.g (v+D.H1Embed ∘ L.z) := by
  classical
  let w : ℝ → D.NormalGraph Γ := fun t => if ht : t ∈ Icc a (a+h) then
    ⟨L.total t,L.total_graph (hG t ht) (hwall t ht) hk⟩ else 0
  let u := v+D.H1Embed ∘ L.z
  have hw (t) (ht : t ∈ Icc a (a+h)) : (w t).val = L.total t := by
    unfold w
    rw [dite_eq_left ht]
  have hc : ContinuousOn w (Icc a (a+h)) :=
    Topology.IsEmbedding.subtypeVal.continuousOn_iff.mpr (L.total_continuous.congr hw)
  have hm := (Energy.Galerkin.continuous_memLp_two hc).mono_measure
    (Measure.restrict_mono Ioo_subset_Icc_self le_rfl)
  have hs := graph_timeH1 (D.normalGraph_memLp hm)
  have hu (t) (ht : t ∈ Icc a (a+h)) : D.normalEmbed Γ (w t) = u t :=
    (congrArg D.H1Embed (hw t ht)).trans (L.total_value hv ht)
  have htime : ContinuousOn u (Icc a (a+h)) :=
    ((D.normalEmbed Γ).continuous.comp_continuousOn hc).congr (fun t ht => (hu _ ht).symm)
  have hu' : (D.normalEmbed Γ ∘ w) =ᵐ[timeMeasure a (a+h)] u :=
    (ae_restrict_mem measurableSet_Ioo).mono fun t ht => hu t (Ioo_subset_Icc_self ht)
  have hx (t) (ht : t ∈ Icc a (a+h)) : u t ∈ D.VGamma Γ := by
    rw [← hu _ ht]
    exact D.VNormal_subset_VGamma Γ (D.normalEmbed_mem Γ (w t))
  have hmem : MemLp u 2 (timeMeasure a (a+h)) := hs.1.ae_eq hu'
  have hmomentum := (L.weak hd hh hG hp he).momentum hmem
    ((ae_restrict_mem measurableSet_Ioo).mono fun _ ht => L.total_value hv (Ioo_subset_Icc_self ht))
    ((ae_restrict_mem measurableSet_Ioo).mono fun t ht => L.total_div (hG t (Ioo_subset_Icc_self ht)))
  refine ⟨D.mixedControl Γ ∘ w,⟨⟨?_,htime a (left_mem_Icc.mpr (le_add_of_nonneg_right hh.le)),
    fun y => htime.inner continuousOn_const,fun t ht => subset_closure (hx t ht),
    ⟨fun t => (w t).val.val.snd,hmem,hs.2.1,?_⟩,
    (ae_restrict_mem measurableSet_Ioo).mono (fun t ht => hx t (Ioo_subset_Icc_self ht)),hmomentum⟩,
    D.mixedControl_regular hm,ae_of_all _ (fun t => D.mixedControl_off_patch Γ (w t)),
    ae_of_all _ (fun t => D.mixedControl_flux Γ (w t)),?_⟩,?_⟩
  · rw [Pi.add_apply,Function.comp_apply,L.initial]
    rfl
  · filter_upwards [hu'] with t ht
    change D.HasGrad (u t) _
    rw [← ht]
    exact D.normalEmbed_hasGrad Γ (w t)
  · filter_upwards [hu'] with t ht
    change ∃ r, D.HasTrace (u t) r ∧ _
    rw [← ht]
    exact ⟨_,D.mixedControl_trace Γ (w t),D.normalWall_ae _⟩
  intro t ht
  rw [Function.comp_apply,D.mixedControl_eq,hw _ (Ioo_subset_Icc_self ht)]
  exact L.total_scalar (hwall _ (Ioo_subset_Icc_self ht))

end NavierStokes.Linear.Boundary
