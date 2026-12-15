module

public import NavierStokes.Control.Lift
public import NavierStokes.Spaces.NormalLift

/-!
# The normal boundary data of a ramp with a homogeneous correction

The corrected velocity has fixed representatives at every time. Its
decomposition as the ramp plus a V-valued correction is used only
almost everywhere in time. Weak continuity handles the exceptional times.
-/

@[expose] public section

open Set MeasureTheory Filter
open scoped RealInnerProductSpace

noncomputable section

namespace NavierStokes.Domain

variable {d : ℕ} {D : Domain d} {Γ : Set (Point d)} {v y : D.Velocity}
  {a : D.Wall ℝ} {u : D.Path} {h T : ℝ} {z : ℝ → D.VGraph}

theorem continuous_time_mem_two {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → E} (hf : Continuous f) (b c : ℝ) : MemLp f 2 (timeMeasure b c) := by
  rw [memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable]
  exact ((hf.norm.pow 2).continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self

def rampControl (a : D.Wall ℝ) (h : ℝ) : ℝ → D.Wall ℝ := fun t => min (t/h) 1 • a

theorem rampControl_regular [NeZero d] (ha : D.HasTrace y (D.normalWall a)) (h T : ℝ) :
    D.TimeTraceHalf (rampControl a h) 0 T := by
  obtain ⟨gy,hgy⟩ := ha.h1
  let Y : D.gradientGraph (Point d) := ⟨WithLp.toLp 2 (y,gy),hgy⟩
  let w := D.normalComponent Y
  have hw : D.HasTrace w.val.fst a := by
    apply (hasTrace_iff_traceMap w).mpr
    rw [show w = D.normalComponent Y from rfl,D.normalComponent_trace,
      (hasTrace_iff_traceMap Y).mp ha,D.component_normalWall]
  have hg : D.HasGrad w.val.fst w.val.snd := w.property
  have hc : Continuous (fun t : ℝ => min (t/h) 1) := by fun_prop
  refine ⟨continuous_time_mem_two (hc.smul continuous_const) _ _,
    fun t => min (t/h) 1 • w.val.fst,fun t => min (t/h) 1 • w.val.snd,
    ⟨continuous_time_mem_two (hc.smul continuous_const) _ _,
      continuous_time_mem_two (hc.smul continuous_const) _ _,
      ae_of_all _ fun t => hg.smul _⟩,ae_of_all _ fun t => hw.smul _⟩

theorem rampControl_flux [NeZero d] (ha : (∫ x, a x ∂D.surface) = 0) (h t : ℝ) :
    Integrable (rampControl a h t) D.surface ∧
      (∫ x, rampControl a h t x ∂D.surface) = 0 := by
  refine ⟨(Lp.memLp _).integrable (by norm_num),?_⟩
  rw [rampControl,integral_congr_ae (Lp.coeFn_smul _ _)]
  simp only [Pi.smul_apply,integral_smul,ha,smul_zero]

theorem ramp_sum_ae (he : ∀ᵐ t ∂timeMeasure 0 T, D.VEmbed (z t) = (u - liftPath v y h) t) :
    ∀ᵐ t ∂timeMeasure 0 T, u t = D.VEmbed (z t) + liftPath v y h t := by
  filter_upwards [he] with t ht
  rw [ht,Pi.sub_apply,sub_add_cancel]

theorem ramp_spatial (hv : v ∈ D.V) (hy : D.H1 y)
    (hz : MemLp z 2 (timeMeasure 0 T))
    (he : ∀ᵐ t ∂timeMeasure 0 T, D.VEmbed (z t) = (u - liftPath v y h) t) :
    ∃ g : ℝ → D.Derivs (Point d), D.TimeH1 u g 0 T := by
  obtain ⟨gv,hgv,_⟩ := hv.2
  obtain ⟨gy,hgy⟩ := hy
  let Q := WithLp.sndL 2 ℝ D.Velocity (D.Derivs (Point d)) ∘L D.VGraph.subtypeL
  let G := fun t : ℝ => (1 - min (t/h) 1) • gv + min (t/h) 1 • gy
  have hc : Continuous G := by unfold G; fun_prop
  refine ⟨(Q ∘ z) + G,?_,(Q.comp_memLp' hz).add (continuous_time_mem_two hc _ _),?_⟩
  · have hm := (D.VEmbed.comp_memLp' hz).add (continuous_time_mem_two (continuous_liftPath v y h) 0 T)
    exact hm.ae_eq ((ramp_sum_ae he).mono fun _ ht => ht.symm)
  · filter_upwards [ramp_sum_ae he] with t ht
    rw [ht]
    exact (D.VEmbed_hasGrad _).add ((hgv.smul _).add (hgy.smul _))

theorem ramp_hasTrace (hv : v ∈ D.V) (ha : D.HasTrace y (D.normalWall a))
    (he : ∀ᵐ t ∂timeMeasure 0 T, D.VEmbed (z t) = (u - liftPath v y h) t) :
    ∀ᵐ t ∂timeMeasure 0 T, D.HasTrace (u t) (D.normalWall (rampControl a h t)) := by
  filter_upwards [ramp_sum_ae he] with t ht
  have H := (D.VEmbed_mem (z t)).2.zero_trace.add
    ((hv.2.zero_trace.smul (1-min (t/h) 1)).add (ha.smul (min (t/h) 1)))
  rw [smul_zero,zero_add,zero_add] at H
  rw [ht,rampControl,map_smul]
  exact H

theorem ramp_mem_normal (hv : v ∈ D.V) (hy : y ∈ D.VNormal Γ)
    (he : ∀ᵐ t ∂timeMeasure 0 T, D.VEmbed (z t) = (u - liftPath v y h) t) :
    ∀ᵐ t ∂timeMeasure 0 T, u t ∈ D.VNormal Γ := by
  filter_upwards [ramp_sum_ae he] with t ht
  rw [ht]
  exact (D.VNormalSpace Γ).add_mem (D.V_subset_VNormal Γ (D.VEmbed_mem _))
    (liftPath_mem hv hy h t)

theorem ramp_weakControlled (hv : v ∈ D.V) (hy : y ∈ D.VNormal Γ) (hT : 0 < T)
    (hz : MemLp z 2 (timeMeasure 0 T))
    (he : ∀ᵐ t ∂timeMeasure 0 T, D.VEmbed (z t) = (u - liftPath v y h) t)
    (h₀ : u 0 = v) (hc : ContinuousWithinAt u (Icc 0 T) 0) (hw : D.WeakOn u 0 T)
    (hp : ∃ p : D.Pressure 0 T, Momentum u 0 p) : D.WeakControlled Γ v u 0 T := by
  have hm := (ramp_mem_normal hv hy he).mono fun _ ht => D.VNormal_subset_VGamma Γ ht
  obtain ⟨_,a',ha',_⟩ := hy
  exact ⟨h₀,hc,hw,fun _ ht => hw.mem_closure hT (D.VGammaSpace Γ) hm ht,
    ramp_spatial hv ha'.h1 hz he,hm,hp⟩

theorem ramp_normalControlled [NeZero d] (hv : v ∈ D.V) (hy : y ∈ D.VNormal Γ)
    (ha : D.HasTrace y (D.normalWall a)) (hflux : (∫ x, a x ∂D.surface) = 0)
    (hT : 0 < T) (hz : MemLp z 2 (timeMeasure 0 T))
    (he : ∀ᵐ t ∂timeMeasure 0 T, D.VEmbed (z t) = (u - liftPath v y h) t)
    (h₀ : u 0 = v) (hc : ContinuousWithinAt u (Icc 0 T) 0) (hw : D.WeakOn u 0 T)
    (hp : ∃ p : D.Pressure 0 T, Momentum u 0 p) :
    D.NormalControlled Γ v (rampControl a h) u 0 T := by
  obtain ⟨_,a',ha',ho⟩ := mem_VNormal_iff_scalar.mp hy
  have hEq := congrArg D.componentWall (ha'.unique ha)
  rw [D.component_normalWall,D.component_normalWall] at hEq
  subst a'
  refine ⟨ramp_weakControlled hv hy hT hz he h₀ hc hw hp, rampControl_regular ha h T,
    ae_of_all _ (fun t => ho.smul _),ae_of_all _ (rampControl_flux hflux h),?_⟩
  filter_upwards [ramp_hasTrace hv ha he] with t ht
  exact ⟨_,ht,D.normalWall_ae _⟩

end NavierStokes.Domain
