module

public import NavierStokes.Stress.RotationTime
public import NavierStokes.Stress.BoxLemma
import Mathlib.Tactic.Ring

@[expose] public section

namespace NavierStokes.Stress.Rotation

noncomputable section

open Set Smooth Filter Topology
open scoped ContDiff RealInnerProductSpace Distributions

open Domain Line

open External External.Rigid MeasureTheory BoxVolume

variable {D : Domain 3} {I K : Set ℝ} {Q : Set (Point 3)} {f : Fin 3 → Smooth (SpaceTime 3)}

variable {L : Type} [Fintype L]

def amended (f : Fin 3 → Smooth (SpaceTime 3)) (W : L → Wave D I Q 2)
    (i : Fin 3) := f i + ∑ l, (W l).F i

theorem amended_inside (hf : ∀ i, Inside (I ×ˢ Q) (f i)) (W : L → Wave D I Q 2)
    (i : Fin 3) : Inside (I ×ˢ Q) (amended f W i) :=
  (hf i).add (Inside.sum fun l => (W l).force i)

theorem amended_assemble (W : L → Wave D I Q 2) (t : ℝ) (x : Point 3) :
    assemble (amended f W) t x = assemble f t x + ∑ l, assemble (W l).F t x := by
  apply ext_inner_right ℝ
  intro v
  rw [← sum_axis v]
  simp only [inner_sum,real_inner_smul_right,inner_add_left,sum_inner,
    NavierStokes.Potential.inner_axis]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.mul_sum,← mul_add]
  change v i * ev (t,x) (amended f W i) = v i * (ev (t,x) (f i) + ∑ l, ev (t,x) ((W l).F i))
  rw [amended,map_add,map_sum]

theorem amended_moment (W : L → Wave D I Q 2) (t : ℝ) (p : Point 3) :
    moment D (amended f W) t p = moment D f t p + ∑ l, moment D (W l).F t p := by
  have hi (g : Fin 3 → Smooth (SpaceTime 3)) :=
    moment_integrable D _ (assemble_slice g t).continuous.continuousOn p
  have hs := integrable_finsetSum Finset.univ (fun l _ => hi (W l).F)
  simp only [moment_apply,amended_assemble,inner_add_left,sum_inner]
  rw [integral_add (hi f) hs,integral_finsetSum _ (fun l _ => hi (W l).F)]

theorem pulse_moment {W : Wave D I Q 2} (H : 𝓓(D.region, ℝ)) (u : Smooth ℝ)
    (h : ∀ i, W.F i = Line.amplitude u (stationaryForce_smooth 2 H i)) (t : ℝ) (p : Point 3) :
    moment D W.F t p = ev t u ^ 2 * scalarMoment D H p := by
  rw [moment_apply,scalarMoment_apply,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem D.isOpen.measurableSet] with x hx
  rw [← real_inner_smul_left]
  congr 1
  ext i
  change ev (t,x) (W.F i) = ev t u ^ 2 * _
  rw [h]
  change ev t u ^ 2 * stationaryForce 2 H i x = _
  rw [stationaryForce,indicator_of_mem hx]
  rfl

theorem zero_of_moment (h : ∀ t p, moment D f t p = 0) : ZeroMoments I D.carrier f := by
  intro t _ b₁ b₂ r
  let p : Point 3 := WithLp.toLp 2 ![b₁,b₂,r]
  rw [← h t p,moment_apply]
  apply integral_congr_ae
  filter_upwards with x
  rw [field_apply,inner_add_right,real_inner_smul_right,real_inner_smul_right,
    NavierStokes.Potential.inner_axis,NavierStokes.Potential.inner_axis]
  rfl


theorem amplitudes_apply (h : Balanced D f) (w : L → momentSpace D field)
    (u : L → Smooth ℝ) (t : ℝ) (p : Point 3)
    (he : synthesis w (fun i => (ev t (u i))^2) = -source h t) :
    (∑ i, ev t (u i) ^ 2 * (w i).val p) = -moment D f t p := by
  let E : momentSpace D field →ₗ[ℝ] ℝ :=
    { toFun := fun m => m.val p
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have h' := congrArg E he
  rw [synthesis_apply,map_sum] at h'

  exact h'

theorem cancel_moments (h : Balanced D f) (hf : ∀ i, Inside (I ×ˢ Q) (f i))
    (ho : IsOpen I) (hQ : D.IsInteriorControl Q) :
    ∃ (s : Finset (D.waveControls Q)) (W : ↥s → Wave D I Q 2),
      ZeroMoments I D.carrier (amended f W) := by
  obtain ⟨s,_,⟨R,hR⟩,⟨c,hc,hc₁⟩⟩ := scalarcone D hQ
  let w := fun i : ↥s => leadingMoment D i.val.val
  obtain ⟨K,u,hK,hi,hu,he⟩ := amplitudes (source_smooth h) (source_time h hf) ho
    (synthesis w) R hR c hc hc₁
  choose W _ hw using fun i : ↥s => external_wave 2 i.val.val hK hi (hu i)
    (show tsupport i.val.val ⊆ Q from i.val.property)
  refine ⟨s,W,zero_of_moment (D := D) ?_⟩
  intro t p
  rw [amended_moment]
  simp_rw [fun i => pulse_moment _ _ (hw i) t p]
  exact (congrArg (moment D f t p + ·) (amplitudes_apply h w u t p (he t))).trans (add_neg_cancel _)

end
end NavierStokes.Stress.Rotation
