module

public import NavierStokes.Linear.WeightedGoal

/-!
# Identifying derivatives of the classical fields in the bulk

The pressure uses the mean-zero normalization at every interior time.
Differentiating the stationary solution operator produces both rates
with that same normalization.
-/

@[expose] public section

open Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section

namespace NavierStokes.Strong

open Domain

variable {d : ℕ} [NeZero d] {D : Domain d} {I : Set ℝ} {t : ℝ}

theorem pressureField_time_ae {f : D.Path} (ho : IsOpen I)
    (h : ∀ k, SmoothOrder D k f I) (ht : t ∈ I) (hd : DifferentiableAt ℝ f t) :
    ∀ᵐ x ∂D.bulk, (D.stokesSolve (deriv f t)).2 x =
      deriv (fun r => pressureField D f (r,x)) t := by
  obtain ⟨g,hg,he⟩ := pressure_tower h
  let A := D.stokesPressure ∘L D.stokesSolve
  have hv : dt g t [] = A (deriv f t) :=
    (hg.hasDeriv ho ht []).unique ((A.hasFDerivAt.comp_hasDerivAt t hd.hasDerivAt).congr_of_eventuallyEq
      (eventually_of_mem (ho.mem_nhds ht) he))
  have ha := ((hg.derivative ho).grad t ht).highRep_ae []
  filter_upwards [ha,ae_restrict_mem D.isOpen.measurableSet] with x hx hmem
  have hc : x ∈ closure D.carrier := subset_closure hmem
  have hy : HasDerivAt (fun s => (s,x)) ((1,0) : SpaceTime d) t :=
    (hasDerivAt_id' t).prodMk (hasDerivAt_const t x)
  have hm : ∀ᶠ s in 𝓝 t, (s,x) ∈ I ×ˢ closure D.carrier :=
    eventually_of_mem (ho.mem_nhds ht) fun _ hs => ⟨hs,hc⟩
  have hz := (hg.joint_deriv ho [] (p := (t,x)) ⟨ht,hc⟩).comp_hasDerivAt t hy hm
  have h0 : jointDiff g [] (t,x) (1,0) = (D.stokesSolve (deriv f t)).2 x := by
    calc
      _ = D.highRep (dt g t []) x := by simp [jointDiff,joint]
      _ = _ := by rw [hx,hv]; rfl
  rw [h0] at hz
  symm
  apply HasDerivAt.deriv
  refine hz.congr_of_eventuallyEq (eventually_of_mem (ho.mem_nhds ht) fun s hs => ?_)
  simp only [pressureField,Function.comp_apply,joint,he s hs]

theorem field_time_ae {u : D.Path} (ho : IsOpen I)
    (h : ∀ k, SmoothOrder D k u I) (ht : t ∈ I) :
    ∀ᵐ x ∂D.bulk, ∀ i, deriv u t x i = deriv (fun r => field u (r,x) i) t := by
  have hd (k) := (h k).derivative ho
  filter_upwards [field_ae hd ht,ae_restrict_mem D.isOpen.measurableSet] with x hx hmem i
  rw [(field_time ho h ht (subset_closure hmem) i).deriv,← hx,field_apply]

end NavierStokes.Strong

namespace NavierStokes.Linear.Background

open Domain Strong

variable {d : ℕ} [NeZero d] {D : Domain d} {B : Background d} {a b t : ℝ}
    {x : D.VGraph} {w : ℝ → D.VGraph} {e : D.Path}

theorem force_velocity_rate
    (hw : Linear.Solution (V := D.VGraph) (H := D.Velocity)
      D.massInclusion (B.backward D) a b x 0 w e) (ht : t ∈ Ioo a b) :
    (D.stokesSolve (deriv (B.force D w) t)).1.val.fst = deriv (D.massInclusion ∘ w) t := by
  let A := D.H10Embed ∘L D.stokesVelocity ∘L D.stokesSolve
  have hf : ContDiffOn ℝ ∞ (B.force D w) (Ioo a b) :=
    hw.smooth_load D.massInclusion_compact D.massInclusion_injective (B.backward_smooth D)
  have hd := (hf.differentiableOn (by simp)).differentiableAt (isOpen_Ioo.mem_nhds ht)
  have he : (D.massInclusion ∘ w) =ᶠ[𝓝 t] A ∘ (B.force D w) := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with r hr
    change D.massInclusion (w r) = (D.stokesSolve (B.force D w r)).1.val.fst
    rw [force_velocity hw hr]
    rfl
  exact ((A.hasFDerivAt.comp_hasDerivAt t hd.hasDerivAt).congr_of_eventuallyEq he).deriv.symm

end NavierStokes.Linear.Background
