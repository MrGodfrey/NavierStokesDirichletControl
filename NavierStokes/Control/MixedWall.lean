module

public import NavierStokes.Spaces.AreaFlux
public import NavierStokes.Spaces.NormalGraph
public import NavierStokes.Equations.RegularTimes

/-!
# Scalar wall control for the mixed velocity graph

The scalar lifting and the wall control are bounded linear images of the
graph-valued velocity. The given weakly continuous trajectory is retained
at every time, including exceptional times of the graph representative.
-/

@[expose] public section

open Set Filter MeasureTheory

noncomputable section

namespace NavierStokes.Domain

variable {d : ℕ} {D : Domain d} {a b : ℝ}

/-- The time norm on the graph controls the bulk and derivative time norms. -/
theorem graph_timeH1 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {w : ℝ → D.gradientGraph E} (hw : MemLp w 2 (timeMeasure a b)) :
    D.TimeH1 (fun t => (w t).val.fst) (fun t => (w t).val.snd) a b := by
  have hm := (D.gradientGraph E).subtypeL.comp_memLp' hw
  exact ⟨(WithLp.fstL 2 ℝ (D.Bulk E) (D.Derivs E)).comp_memLp' hm,
    (WithLp.sndL 2 ℝ (D.Bulk E) (D.Derivs E)).comp_memLp' hm,
    ae_of_all _ (fun t => (w t).property)⟩

variable [NeZero d] (D) (Γ : Set (Point d))

def mixedScalarLift : D.NormalGraph Γ →L[ℝ] D.gradientGraph ℝ :=
  D.normalComponent ∘L (D.NormalGraph Γ).subtypeL

def mixedControl : D.NormalGraph Γ →L[ℝ] D.Wall ℝ :=
  D.traceMap ℝ ∘L D.mixedScalarLift Γ

theorem mixedControl_eq (w : D.NormalGraph Γ) :
    D.mixedControl Γ w = D.componentWall (D.traceMap (Point d) w.val) :=
  D.normalComponent_trace w.val

theorem mixedControl_trace (w : D.NormalGraph Γ) :
    D.HasTrace (D.normalEmbed Γ w) (D.normalWall (D.mixedControl Γ w)) := by
  rw [D.mixedControl_eq,((D.mem_NormalGraph_trace Γ w.val).mp w.property).2.1]
  exact hasTrace_traceMap w.val

theorem mixedControl_off_patch (w : D.NormalGraph Γ) : D.OffPatchZero Γ (D.mixedControl Γ w) := by
  rw [D.mixedControl_eq]
  exact ((D.mem_NormalGraph_trace Γ w.val).mp w.property).2.2

theorem mixedControl_flux (w : D.NormalGraph Γ) :
    Integrable (D.mixedControl Γ w) D.surface ∧ (∫ x, D.mixedControl Γ w x ∂D.surface) = 0 :=
  normalWall_flux (D.normalEmbed_divFree Γ w) (D.mixedControl_trace Γ w)

variable {Γ} {z : ℝ → D.NormalGraph Γ} {u : D.Path} {x : D.Velocity} {T : ℝ}

omit [NeZero d] in
theorem normalGraph_memLp (hz : MemLp z 2 (timeMeasure a b)) :
    MemLp (fun t => (z t).val) 2 (timeMeasure a b) :=
  isometry_subtype_coe.lipschitzWith.comp_memLp rfl hz

theorem mixedControl_regular (hz : MemLp z 2 (timeMeasure a b)) :
    D.TimeTraceHalf (D.mixedControl Γ ∘ z) a b :=
  ⟨(D.traceMap ℝ).comp_memLp' (D.normalComponent.comp_memLp' (D.normalGraph_memLp hz)),
    _,_,graph_timeH1 (D.normalComponent.comp_memLp' (D.normalGraph_memLp hz)),
    ae_of_all _ (fun t => hasTrace_traceMap (D.mixedScalarLift Γ (z t)))⟩

theorem mixed_normalControlled (hT : 0 < T) (hz : MemLp z 2 (timeMeasure 0 T))
    (he : ∀ᵐ t ∂timeMeasure 0 T, D.normalEmbed Γ (z t) = u t)
    (h₀ : u 0 = x) (hc : ContinuousWithinAt u (Icc 0 T) 0) (hw : D.WeakOn u 0 T)
    (hp : ∃ p : D.Pressure 0 T, Momentum u 0 p) :
    ∃ c, D.NormalControlled Γ x c u 0 T := by
  have ha : ∀ᵐ t ∂timeMeasure 0 T, u t ∈ D.VGamma Γ := by
    filter_upwards [he] with t ht
    rw [← ht]
    exact D.VNormal_subset_VGamma Γ (D.normalEmbed_mem Γ (z t))
  have hs := graph_timeH1 (D.normalGraph_memLp hz)
  refine ⟨D.mixedControl Γ ∘ z,⟨h₀,hc,hw,
    fun _ ht => hw.mem_closure hT (D.VGammaSpace Γ) ha ht,
    ⟨fun t => (z t).val.val.snd,hs.1.ae_eq he,hs.2.1,?_⟩,
    ha,hp⟩,D.mixedControl_regular hz,ae_of_all _ (fun t => D.mixedControl_off_patch Γ (z t)),
    ae_of_all _ (fun t => D.mixedControl_flux Γ (z t)),?_⟩
  · filter_upwards [he] with t ht
    rw [← ht]
    exact D.normalEmbed_hasGrad Γ (z t)
  · filter_upwards [he] with t ht
    rw [← ht]
    exact ⟨_,D.mixedControl_trace Γ (z t),D.normalWall_ae _⟩

end NavierStokes.Domain
