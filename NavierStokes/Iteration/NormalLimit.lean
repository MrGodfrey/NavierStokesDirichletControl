module

public import NavierStokes.Iteration.Interior
public import NavierStokes.Pressure.SeparatedGraph
public import NavierStokes.Control.MixedWall

/-!
# Accumulation of normal controls

At a mixed wall we cannot use the zero-boundary energy estimate for the
whole velocity. We use a bound for the integrals of its squared gradients
on finite prefixes. No summability of the local trace liftings is needed.
-/

@[expose] public section

open Set MeasureTheory Filter
open scoped Topology RealInnerProductSpace

noncomputable section

namespace NavierStokes

namespace Domain

variable {d : ℕ} [NeZero d] {D : Domain d} {a b : ℝ} {u : D.Path}
  {g : ℝ → D.Derivs (Point d)} {c : ℝ → D.Wall ℝ}

theorem TimeH1.normal_regular (hg : D.TimeH1 u g a b)
    (hc : ∀ᵐ t ∂timeMeasure a b, ∃ h : D.Wall (Point d),
      D.HasTrace (u t) h ∧ ∀ᵐ y ∂D.surface, h y = c t y • D.normal y) :
    D.TimeTraceHalf c a b := by
  let P := (D.gradientGraph (Point d)).orthogonalProjectionOnto
  let z : ℝ → D.gradientGraph (Point d) := fun t => P (WithLp.toLp 2 (u t,g t))
  have hz : MemLp z 2 (timeMeasure a b) := P.comp_memLp' hg.memLp_jet
  have hm := D.normalComponent.comp_memLp' hz
  have he : (D.traceMap ℝ ∘ D.normalComponent ∘ z) =ᵐ[timeMeasure a b] c := by
    filter_upwards [hg.2.2,hc] with t ht hc
    obtain ⟨h,hh,ha⟩ := hc
    have hE : (z t).val = WithLp.toLp 2 (u t,g t) :=
      Submodule.starProjection_eq_self_iff.mpr ht
    have hF : (z t).val.fst = u t := congrArg WithLp.fst hE
    have hN : h = D.normalWall (c t) := Lp.ext (EventuallyEq.trans ha (D.normalWall_ae (c t)).symm)
    have hT : D.traceMap (Point d) (z t) = h :=
      (hasTrace_iff_traceMap (z t)).mp (by rwa [hF])
    simp only [Function.comp_apply,D.normalComponent_trace,hT,hN,D.component_normalWall]
  refine ⟨((D.traceMap ℝ).comp_memLp' hm).ae_eq he,_,_,graph_timeH1 hm,?_⟩
  filter_upwards [he] with t ht
  rw [← ht]
  exact hasTrace_traceMap _

end Domain

namespace Iteration.Exhaust

variable {a b : ℝ} (s : Exhaust a b)
  {d : ℕ} [NeZero d] {D : Domain d} {u : D.Path} {x : D.Velocity}
  {Γ : Set (Point d)} {c : ℝ → D.Wall ℝ}

theorem normal_limit
    (hp : ∀ n, D.NormalControlled Γ x c u a (s.time (n+1)))
    (hb : ContinuousWithinAt u (Icc a b) b)
    (hi : Integrable (fun t => ‖grad u t‖^2) (timeMeasure a b)) :
    D.NormalControlled Γ x c u a b := by
  have hw := s.weak (fun n => (hp n).weak) (fun _ => hb.inner continuousWithinAt_const)
  have hG : ∀ n, D.TimeH1 u (grad u) a (s.time (n+1)) := by
    intro n
    obtain ⟨_,hg⟩ := (hp n).spatial
    exact time_grad hg
  have hu := s.velocity hw (fun n => (hG n).1.aestronglyMeasurable) 2
  have hg : D.TimeH1 u (grad u) a b :=
    ⟨hu,(memLp_two_iff_integrable_sq_norm (s.measurable fun n =>
      (hG n).2.1.aestronglyMeasurable)).mpr hi,s.ae fun n => (hG n).2.2⟩
  have hd := s.ae (P := fun t => u t ∈ D.VGamma Γ) fun n => (hp n).admissible
  have hn : ∀ᵐ t ∂timeMeasure a b, ∃ h : D.Wall (Point d),
      D.HasTrace (u t) h ∧ ∀ᵐ y ∂D.surface, h y = c t y • D.normal y :=
    s.ae fun n => (hp n).normal
  refine ⟨⟨(hp 0).initial,?_,hw,fun t ht => hw.mem_closure s.pos (D.VGammaSpace Γ) hd ht,
    ⟨grad u,hg⟩,hd,s.momentum hu continuous_const (fun n => (hp n).momentum)⟩,
    hg.normal_regular hn,s.ae (fun n => (hp n).off_patch),s.ae (fun n => (hp n).flux),hn⟩
  apply (hp 0).strong_initial.mono_of_mem_nhdsWithin
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds s.first)]
    with r hr hr' using ⟨hr.1,hr'⟩

end Iteration.Exhaust

end NavierStokes
