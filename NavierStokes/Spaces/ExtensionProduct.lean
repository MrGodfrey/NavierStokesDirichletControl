module

public import NavierStokes.Spaces.TraceMap

/-!
# Smooth matrix multiplication on H¹ commutes with restriction
-/

@[expose] public section

open Set Filter MeasureTheory
open scoped ContDiff ENNReal

noncomputable section

namespace NavierStokes.Domain

structure Multiplier (d : ℕ) (E F : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] where
  val : Point d → E →L[ℝ] F
  smooth : ContDiff ℝ ∞ val
  compact : HasCompactSupport val

namespace Multiplier

variable {d : ℕ} {D : Domain d} {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] (A : Multiplier d E F)

def deriv (i : Fin d) : Multiplier d E F where
  val x := fderiv ℝ A.val x (axis i)
  smooth := (A.smooth.fderiv_right (by simp)).clm_apply contDiff_const
  compact := A.compact.fderiv_apply ℝ _

def act (μ : Measure (Point d)) : Lp E 2 μ →L[ℝ] Lp F 2 μ :=
  (ContinuousLinearMap.id ℝ (E →L[ℝ] F)).holderL μ ⊤ 2 2
    ((A.smooth.continuous.memLp_top_of_hasCompactSupport A.compact μ).toLp _)

theorem act_ae {μ : Measure (Point d)} (u : Lp E 2 μ) :
    ⇑(A.act μ u) =ᵐ[μ] (fun x => A.val x (u x)) := by
  have hm := A.smooth.continuous.memLp_top_of_hasCompactSupport A.compact μ
  refine ((ContinuousLinearMap.id ℝ (E →L[ℝ] F)).coeFn_holder (r := 2) (hm.toLp _) u).trans ?_
  filter_upwards [hm.coeFn_toLp] with x hx
  rw [hx]
  rfl

def jet (D : Domain d) : D.Jet E →L[ℝ] D.Jet F :=
  let P := WithLp.fstL 2 ℝ (D.Bulk E) (D.Derivs E)
  let Q := WithLp.sndL 2 ℝ (D.Bulk E) (D.Derivs E)
  let B := A.act D.bulk
  let G : D.Jet E →L[ℝ] D.Derivs F :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => D.Bulk F)).symm.toContinuousLinearMap ∘L
      ContinuousLinearMap.pi fun i =>
        B ∘L PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin d => D.Bulk E) i ∘L Q +
          (A.deriv i).act D.bulk ∘L P
  (WithLp.prodContinuousLinearEquiv 2 ℝ (D.Bulk F) (D.Derivs F)).symm.toContinuousLinearMap ∘L
    ((B ∘L P).prod G)

theorem jet_fst (z : D.Jet E) : (A.jet D z).fst = A.act D.bulk z.fst := rfl

theorem jet_snd (z : D.Jet E) (i : Fin d) : (A.jet D z).snd i =
    A.act D.bulk (z.snd i) + (A.deriv i).act D.bulk z.fst := rfl

theorem represents {z : D.Jet E} {f : Point d → E} (hf : D.Represents z f) :
    D.Represents (A.jet D z) (fun x => A.val x (f x)) := by
  refine ⟨A.smooth.clm_apply hf.1,?_,?_⟩
  · refine (A.act_ae z.fst).trans ?_
    filter_upwards [hf.2.1] with x hx
    rw [hx]
  · intro i
    rw [A.jet_snd]
    refine (Lp.coeFn_add _ _).trans ?_
    filter_upwards [A.act_ae (z.snd i),(A.deriv i).act_ae z.fst,hf.2.1,hf.2.2 i] with x hx hy hz hi
    rw [Pi.add_apply,hx,hy,hz,hi,fderiv_clm_apply (A.smooth.differentiable (by simp) x)
      (hf.1.differentiable (by simp) x)]
    rfl

theorem traceClosure {z : D.Jet E} {h : D.Wall E} (hz : (z,h) ∈ closure (D.traceJets E)) :
    (A.jet D z,A.act D.surface h) ∈ closure (D.traceJets F) := by
  let T : D.Jet E × D.Wall E → D.Jet F × D.Wall F :=
    fun p => (A.jet D p.1,A.act D.surface p.2)
  have hc : Continuous T := ((A.jet D).continuous.comp continuous_fst).prodMk
    ((A.act D.surface).continuous.comp continuous_snd)
  change T (z,h) ∈ _
  refine closure_mono ?_ (mem_closure_image hc.continuousAt hz)
  rintro _ ⟨⟨w,k⟩,⟨f,hf,hk⟩,rfl⟩
  refine ⟨_,A.represents hf,(A.act_ae k).trans ?_⟩
  filter_upwards [hk] with x hx
  change k x = _ at hx
  rw [hx]

variable [CompleteSpace F]

theorem hasTrace {u : D.Bulk E} {h : D.Wall E} (hu : D.HasTrace u h) :
    D.HasTrace (A.act D.bulk u) (A.act D.surface h) := by
  obtain ⟨g,_,hc⟩ := hu
  exact (mem_traceClosure_iff.mp (A.traceClosure hc)).2

variable [NeZero d] [CompleteSpace E]

theorem jet_mem (z : D.gradientGraph E) : A.jet D z.val ∈ D.gradientGraph F := by
  have hz : D.HasGrad z.val.fst z.val.snd := z.property
  obtain ⟨h,hh⟩ := hz.exists_trace
  exact (mem_traceClosure_iff.mp (A.traceClosure hh)).1

def onH1 (D : Domain d) : D.gradientGraph E →L[ℝ] D.gradientGraph F :=
  (A.jet D ∘L (D.gradientGraph E).subtypeL).codRestrict _ A.jet_mem

theorem onH1_ae (z : D.gradientGraph E) :
    ⇑(A.onH1 D z).val.fst =ᵐ[D.bulk] fun x => A.val x (z.val.fst x) :=
  A.act_ae z.val.fst

theorem traceMap_eq (z : D.gradientGraph E) :
    D.traceMap F (A.onH1 D z) = A.act D.surface (D.traceMap E z) :=
  (hasTrace_iff_traceMap _).mp (A.hasTrace (hasTrace_traceMap z))

theorem traceMap_ae (z : D.gradientGraph E) :
    ⇑(D.traceMap F (A.onH1 D z)) =ᵐ[D.surface] fun x => A.val x (D.traceMap E z x) := by
  rw [A.traceMap_eq]
  exact A.act_ae _

end Multiplier

end NavierStokes.Domain
