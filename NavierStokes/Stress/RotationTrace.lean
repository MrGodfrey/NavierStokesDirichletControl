module

public import NavierStokes.Stress.RotationPhase
import Mathlib.Tactic.Ring

@[expose] public section

namespace NavierStokes.Stress.Rotation

noncomputable section

open Set Smooth Filter Topology
open scoped ContDiff RealInnerProductSpace Distributions

open Domain Line

open External External.Rigid MeasureTheory BoxVolume

variable {D : Domain 3} {I K : Set ℝ} {Q : Set (Point 3)} {f : Fin 3 → Smooth (SpaceTime 3)}

theorem external_trace (H : 𝓓(D.region, ℝ)) {u : Smooth ℝ} (hc : IsCompact K) (hi : K ⊆ I) (hu : Supported K u)
    (hQ : tsupport H ⊆ Q) : ∃ w : Wave D I Q 2, ∀ t, EqOn (w.A t) (ev t u • D.waveVelocity (axis 2) H) (closure D.carrier) := by
  let ψ := D.waveSource (axis 2) H
  obtain ⟨f,hf,hk,he⟩ := D.extend_closure (D.testPotential_smooth ψ).1
  have ha := stationary_smooth 2 H hf
  have hb := stationary_eq 2 H hf he
  have hw (t : ℝ) := (D.waveVelocity_potential (axis 2) H).smul (ev t u)
  have hh (t : ℝ) {x : Point 3} (hx : x ∈ D.carrier) :
      ev t u • stationary 2 H f =ᶠ[𝓝 x] ev t u • D.waveVelocity (axis 2) H := by
    filter_upwards [D.isOpen.mem_nhds hx] with y hy
    rw [Pi.smul_apply,Pi.smul_apply,hb (subset_closure hy)]
  refine ⟨⟨fun t => ev t u • stationary 2 H f,pulse u hf,pulse u H.contDiff,
    fun i => Line.amplitude u (stationaryForce_smooth 2 H i),
    pulse_inside hc hi hu hf hk (subset_univ _),
    pulse_inside hc hi hu H.contDiff H.hasCompactSupport hQ,?_,
    ((regular u).comp contDiff_fst).smul (ha.comp contDiff_snd),?_,?_,?_,?_,?_⟩,
    fun t x hx => congrArg (ev t u • ·) (hb hx)⟩
  · intro i
    have hs := amplitude_support (stationaryForce_smooth 2 H i) hu hc.isClosed
    exact ⟨hs.compact (hc.prod (stationaryForce_compact 2 H i)),
      Set.Subset.trans hs (prod_mono hi ((stationaryForce_support 2 H i).trans hQ))⟩
  · intro t x
    change ev t u • (gradient f x + H x • axis 2) =
      gradient (ev t u • f) x + (ev t u * H x) • axis 2
    rw [gradient,gradient,fderiv_const_smul (hf.differentiable (by simp) x),map_smul,
      smul_add,mul_smul]
  · intro t x hx
    rw [← (hw t).div x hx]
    apply Finset.sum_congr rfl
    intro i _
    exact DFunLike.congr_fun (EventuallyEq.fderiv_eq
      (show (fun y => (ev t u • stationary 2 H f) y i) =ᶠ[𝓝 x]
        (fun y => (ev t u • D.waveVelocity (axis 2) H) y i) from
          (hh t hx).mono fun y h => congrArg (fun v : Point 3 => v i) h)) _
  · intro t x hx
    rw [Pi.smul_apply,hb (frontier_subset_closure hx)]
    exact (hw t).tangent x hx
  · intro t
    change (∫ x, ev t u * f x ∂D.bulk) = 0
    have hm : f =ᵐ[D.bulk] D.testPotential ψ :=
      (ae_restrict_mem D.isOpen.measurableSet).mono fun _ hy => (he (subset_closure hy)).symm
    rw [integral_const_mul,integral_congr_ae hm,D.testPotential_mass,mul_zero]
  intro t x hx i
  change ev t u ^ 2 * stationaryForce 2 H i x = _
  rw [stationaryForce,indicator_of_mem hx,meanForce_congr (hh t hx),
    Line.meanForce_scale (closure_diff_at (D.waveVelocity_potential (axis 2) H).smooth hx)]
  rfl

theorem trace_wave (M : Mode D Q) (i : Bool) {u : Smooth ℝ} (hc : IsCompact K)
    (hi : K ⊆ I) (hu : Supported K u) :
    ∃ w : Wave D I Q 2, ∀ t, ∀ x ∈ frontier D.carrier,
      w.A t x = ev t u • gradient (φmode M i) x ∧
      D.surfaceDiv (w.A t) x = ev t u * D.surfaceDiv (gradient (φmode M i)) x := by
  obtain ⟨w,hw⟩ := external_trace (input M i) hc hi hu (inside M i)
  refine ⟨w,fun t x hx => ?_⟩
  have h := rep M i
  have hc' := frontier_subset_closure hx
  have he : EqOn (w.A t) (ev t u • gradient (φmode M i))
      (closure D.carrier \ tsupport (input M i)) := by
    intro y hy
    rw [hw t hy.1,Pi.smul_apply,Pi.smul_apply,waveVelocity,h.velocity hy.1,
      image_eq_zero_of_notMem_tsupport hy.2,zero_smul,add_zero]
  have hn : (tsupport (input M i))ᶜ ∈ 𝓝 x :=
    (isClosed_tsupport _).isOpen_compl.mem_nhds
      (fun h' => (D.isOpen.frontier_eq ▸ hx : x ∈ closure D.carrier \ D.carrier).2
        ((input M i).tsupport_subset h'))
  have hh : w.A t =ᶠ[𝓝[closure D.carrier] x] ev t u • gradient (φmode M i) :=
    mem_of_superset (inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds hn)) (fun _ hy => he hy)
  have hd := (grad_regular h.regular).differentiable (by simp) x
  have hd' := (Osc.Regular.slice w.smooth t).differentiable (by simp) x
  have h₀ := hh.fderivWithin_eq_of_mem (𝕜 := ℝ) hc'
  rw [fderivWithin_eq_fderiv (D.uniqueDiffOn_closure x hc') hd',
    fderivWithin_eq_fderiv (D.uniqueDiffOn_closure x hc') (hd.const_smul _)] at h₀
  refine ⟨(hw t hc').trans (congrArg (ev t u • ·) (h.boundary hx)),?_⟩
  rw [← D.surfaceDiv_smul (ev t u) hd]
  simp only [surfaceDiv,h₀]
  rfl


abbrev Index := Bool × Bool
def freq : Bool → ℕ | false => 1 | true => 2
def tone (i : Index) := freq i.1
def sign (i : Index) := spinUnit i.2
theorem freq_pos (i : Bool) : 0 < freq i := by cases i <;> decide
theorem freq_inj : Function.Injective freq := by decide

structure Data (D : Domain 3) (I : Set ℝ) (Q : Set (Point 3)) where
  M : Bool → Mode D Q
  α : Bool → Smooth ℝ
  W : Index → Wave D I Q 2
  trace : ∀ i t, ∀ x ∈ frontier D.carrier,
    (W i).A t x = ev t (α i.1) • gradient (φmode (M i.1) i.2) x ∧
    D.surfaceDiv ((W i).A t) x = ev t (α i.1) * D.surfaceDiv (gradient (φmode (M i.1) i.2)) x

def Data.Cancels (B : Data D I Q) (p : Point 3) (f : Fin 3 → Smooth (SpaceTime 3)) :=
  ∀ (T : D.TubeWidth) (t : ℝ),
    moment D f t p + ∑ i, ev t (B.α i) ^ 2 * (B.M i).moment T (freq i) p = 0

theorem data_exists (ho : IsOpen I) (hQ : D.IsInteriorControl Q)
    {p : Point 3} (hp : p ∈ tangentMotions D field) (hu : p 2 = 1)
    (hf : ∀ i, Inside (I ×ˢ Q) (f i)) :
    ∃ B : Data D I Q, B.Cancels p f := by
  obtain ⟨A,B,hAB⟩ := torquewave hQ hp hu (freq_pos false) (freq_pos true)
  obtain ⟨K,u,v,hK,hI,h₁,h₂,he⟩ := opposite (D := D) (p := p) ho hf
  let M := fun i : Bool => if i then B else A
  let α := fun i : Bool => if i then v else u
  have hα (i : Bool) : Supported K (α i) := by cases i;exact h₁;exact h₂
  choose W hW using fun i : Index => trace_wave (M i.1) i.2 hK hI (hα i.1)
  refine ⟨⟨M,α,W,hW⟩,fun T t => ?_⟩
  change moment D f t p + ∑ i, ev t (α i) ^ 2 * (M i).moment T (freq i) p = 0
  rw [Fintype.sum_bool,add_comm]
  simp only [M,α,Bool.false_eq_true,↓reduceIte,(hAB T).1,(hAB T).2]
  linarith [he t]

end
end NavierStokes.Stress.Rotation
