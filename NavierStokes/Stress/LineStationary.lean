module

public import NavierStokes.Stress.LineWave
public import NavierStokes.Spaces.Whitney
public import NavierStokes.Potential.MotionField
import Mathlib.Tactic.Ring

@[expose] public section

namespace NavierStokes.Stress.Line

noncomputable section

open Set Smooth Filter Topology
open scoped ContDiff RealInnerProductSpace Distributions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

open Domain MeasureTheory

variable {d : ℕ} {I K : Set ℝ} {Q : Set (Point d)} {D : Domain d}

def pulse (u : Smooth ℝ) {f : Point d → ℝ} (hf : ContDiff ℝ ∞ f) : Smooth (SpaceTime d) :=
  ⟨fun z => ev z.1 u * f z.2, ((regular u).comp contDiff_fst).mul (hf.comp contDiff_snd)⟩

theorem pulse_inside {u : Smooth ℝ} (hc : IsCompact K) (hi : K ⊆ I) (hu : Supported K u)
    {f : Point d → ℝ} (hf : ContDiff ℝ ∞ f) (hk : HasCompactSupport f)
    (hQ : tsupport f ⊆ Q) : Inside (I ×ˢ Q) (pulse u hf) := by
  have hs : Supported (K ×ˢ tsupport f) (pulse u hf) := by
    apply supported_of_off (hc.isClosed.prod (isClosed_tsupport _))
    intro z hz
    change ev z.1 u * f z.2 = 0
    by_cases ht : z.1 ∈ K
    · rw [image_eq_zero_of_notMem_tsupport (f := f) (x := z.2) fun h => hz ⟨ht,h⟩,mul_zero]
    rw [hu.off _ ht,zero_mul]
  exact ⟨hs.compact (hc.prod hk),Set.Subset.trans hs (prod_mono hi hQ)⟩

variable [NeZero d] (j : Fin d) (H : 𝓓(D.region, ℝ))

def stationaryForce (i : Fin d) (x : Point d) :=
  D.carrier.indicator (Domain.meanForce (D.waveVelocity (axis j) H)) x i

theorem stationaryForce_smooth (i : Fin d) : ContDiff ℝ ∞ (stationaryForce j H i) :=
  contDiff_euclidean.mp (D.waveForce_compact (axis j) H).1 i

theorem stationaryForce_support (i : Fin d) : tsupport (stationaryForce j H i) ⊆ tsupport H := by
  refine closure_minimal ?_ (isClosed_tsupport _)
  intro x hx
  apply (D.waveForce_compact (axis j) H).2.2
  apply subset_tsupport
  intro he
  apply hx
  rw [stationaryForce,he];rfl

theorem stationaryForce_compact (i : Fin d) : HasCompactSupport (stationaryForce j H i) :=
  H.hasCompactSupport.of_isClosed_subset (isClosed_tsupport _) (stationaryForce_support j H i)

theorem stationaryForce_integral (i : Fin d) :
    (∫ x in D.carrier, stationaryForce j H i x) =
    ∫ x, Domain.meanForce (D.waveVelocity (axis j) H) x i ∂D.bulk := by
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem D.isOpen.measurableSet] with x hx
  rw [stationaryForce,indicator_of_mem hx]

def stationary (f : Point d → ℝ) (x : Point d) := gradient f x + H x • axis j

omit [NeZero d] in
theorem stationary_smooth {f : Point d → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (stationary j H f) :=
  ((InnerProductSpace.toDual ℝ (Point d)).symm.contDiff.comp (hf.fderiv_right (by simp))).add
    (H.contDiff.smul contDiff_const)

theorem stationary_eq {f : Point d → ℝ} (hf : ContDiff ℝ ∞ f)
    (he : EqOn (D.testPotential (D.waveSource (axis j) H)) f (closure D.carrier)) :
    EqOn (stationary j H f) (D.waveVelocity (axis j) H) (closure D.carrier) := by
  intro x hx
  rw [stationary,waveVelocity,testVelocity,gradientWithin,fderivWithin_congr' he hx,
    fderivWithin_eq_fderiv (D.uniqueDiffOn_closure _ hx) (hf.differentiable (by simp) x)]
  rfl

theorem external_wave {u : Smooth ℝ} (hc : IsCompact K) (hi : K ⊆ I) (hu : Supported K u)
    (hQ : tsupport H ⊆ Q) : ∃ w : Wave D I Q j, w.H = pulse u H.contDiff ∧
      ∀ i, w.F i = amplitude u (stationaryForce_smooth j H i) := by
  let ψ := D.waveSource (axis j) H
  obtain ⟨f,hf,hk,he⟩ := D.extend_closure (D.testPotential_smooth ψ).1
  have ha := stationary_smooth j H hf
  have hb := stationary_eq j H hf he
  have hw (t : ℝ) := (D.waveVelocity_potential (axis j) H).smul (ev t u)
  have hh (t : ℝ) {x : Point d} (hx : x ∈ D.carrier) :
      ev t u • stationary j H f =ᶠ[𝓝 x] ev t u • D.waveVelocity (axis j) H := by
    filter_upwards [D.isOpen.mem_nhds hx] with y hy
    rw [Pi.smul_apply,Pi.smul_apply,hb (subset_closure hy)]
  refine ⟨⟨fun t => ev t u • stationary j H f,pulse u hf,pulse u H.contDiff,
    fun i => amplitude u (stationaryForce_smooth j H i),
    pulse_inside hc hi hu hf hk (subset_univ _),
    pulse_inside hc hi hu H.contDiff H.hasCompactSupport hQ,?_,
    ((regular u).comp contDiff_fst).smul (ha.comp contDiff_snd),?_,?_,?_,?_,?_⟩,
    rfl,fun _ => rfl⟩
  · intro i
    have hs := amplitude_support (stationaryForce_smooth j H i) hu hc.isClosed
    exact ⟨hs.compact (hc.prod (stationaryForce_compact j H i)),
      Set.Subset.trans hs (prod_mono hi ((stationaryForce_support j H i).trans hQ))⟩
  · intro t x
    change ev t u • (gradient f x + H x • axis j) =
      gradient (ev t u • f) x + (ev t u * H x) • axis j
    rw [gradient,gradient,fderiv_const_smul (hf.differentiable (by simp) x),map_smul,
      smul_add,mul_smul]
  · intro t x hx
    rw [← (hw t).div x hx]
    apply Finset.sum_congr rfl
    intro i _
    exact DFunLike.congr_fun (EventuallyEq.fderiv_eq
      (show (fun y => (ev t u • stationary j H f) y i) =ᶠ[𝓝 x]
        (fun y => (ev t u • D.waveVelocity (axis j) H) y i) from
          (hh t hx).mono fun y h => congrArg (fun v : Point d => v i) h)) _
  · intro t x hx
    rw [Pi.smul_apply,hb (frontier_subset_closure hx)]
    exact (hw t).tangent x hx
  · intro t
    change (∫ x, ev t u * f x ∂D.bulk) = 0
    have hm : f =ᵐ[D.bulk] D.testPotential ψ :=
      (ae_restrict_mem D.isOpen.measurableSet).mono fun _ hy => (he (subset_closure hy)).symm
    rw [integral_const_mul,integral_congr_ae hm,D.testPotential_mass,mul_zero]
  intro t x hx i
  change ev t u ^ 2 * stationaryForce j H i x = _
  rw [stationaryForce,indicator_of_mem hx,meanForce_congr (hh t hx),
    meanForce_scale (closure_diff_at (D.waveVelocity_potential (axis j) H).smooth hx)]
  rfl

end
end NavierStokes.Stress.Line
