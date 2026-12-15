module

public import NavierStokes.Stress.RotationSignal
import Mathlib.Tactic.Ring

@[expose] public section

namespace NavierStokes.Stress.Rotation

noncomputable section

open Set Smooth Filter Topology
open scoped ContDiff RealInnerProductSpace Distributions

open Domain Line

open External External.Rigid MeasureTheory BoxVolume

variable {D : Domain 3} {I K : Set ℝ} {Q : Set (Point 3)} {f : Fin 3 → Smooth (SpaceTime 3)}

open Layers Osc

variable {p : Point 3} {B : Data D I Q} {T : D.TubeWidth} {a b t δ C κ ε : ℝ}
  {J : Type} [Fintype J] {c : FourierSum 3 J} (S : B.Layer T a b c δ C κ)

def Z : Field 3 := spinSignal B δ + S.R

theorem Z_regular : Regular (Z S) :=
  regular_add (spinSignal_regular B δ) S.repair

theorem Z_div (ht : t ∈ Icc a b) {x : Point 3} (hx : x ∈ D.carrier) :
    Piola.div (Z S t) x = 0 := by
  rw [Z,div_add (spinSignal_regular B δ) S.repair,spinSignal_div _ _ _ hx,S.divR _ ht _ hx,add_zero]

theorem Z_solenoidal (ht : t ∈ Icc a b) : D.SmoothSolenoidal (Z S t) := by
  have hs := (Z_regular S).slice t
  exact ⟨hs.contDiffOn,fun x hx => by
    rw [← Piola.div_coords (hs.differentiable (by simp) x)]
    exact Z_div S ht hx⟩

/-- Use the ambient gradient for the support argument. It agrees with the
physical repair throughout the fluid on the time interval. -/
def ambientZ : Field 3 := fun s x => spinSignal B δ s x + gradient (S.P s) x

theorem ambientZ_regular : Regular (ambientZ S) :=
  regular_add (spinSignal_regular B δ)
    (show Regular (fun s => gradient (S.P s)) from
      (InnerProductSpace.toDual ℝ (Point 3)).symm.contDiff.comp (spatial_smooth S.potential))

theorem ambientZ_eq (ht : t ∈ Icc a b) {x : Point 3} (hx : x ∈ D.carrier) :
    ambientZ S t =ᶠ[𝓝 x] Z S t :=
  (D.isOpen.eventually_mem hx).mono fun y hy => by
    rw [ambientZ,S.grad _ ht _ hy];rfl

def impulse : Force 3 := (paired (ambientZ S) (ambientZ S)).uncurry

theorem impulse_smooth : ContDiff ℝ ∞ (impulse S) :=
  (ambientZ_regular S).paired (ambientZ_regular S)

theorem impulse_eq (ht : t ∈ Icc a b) {x : Point 3} (hx : x ∈ D.carrier) :
    impulse S (t,x) = Domain.crossForce (Z S t) (Z S t) x := by
  have he := ambientZ_eq S ht hx
  have hg : (fun y => ⟪ambientZ S t y,ambientZ S t y⟫) =ᶠ[𝓝 x]
      (fun y => ⟪Z S t y,Z S t y⟫) := he.mono fun _ h => by simp only [h]
  change Domain.crossForce (ambientZ S t) (ambientZ S t) x = _
  rw [Domain.crossForce,Domain.crossForce,gradient,gradient,he.fderiv_eq,he.self_of_nhds,
    hg.fderiv_eq]

theorem impulse_inside :
    HasCompactSupport (impulse S) ∧ tsupport (impulse S) ⊆ I ×ˢ Q := by
  let H := spinOscillate δ (fun i => (B.W i).H)
  let ψ := spinOscillate δ (fun i => (B.W i).φ)
  have hH : Inside (I ×ˢ Q) H := spinOscillate_inside δ fun i => (B.W i).input
  suffices hs : tsupport (impulse S) ⊆ tsupport H.val from
    ⟨hH.1.of_isClosed_subset (isClosed_tsupport _) hs,hs.trans hH.2⟩
  apply closure_minimal _ (isClosed_tsupport _)
  rintro ⟨s,x⟩ hx
  by_contra hn
  have hp := scalar_slice S.potential s
  have hψ := atTime_smooth ψ s
  have he : ambientZ S s =ᶠ[𝓝 x] gradient (atTime ψ s + S.P s) := by
    have hh := (continuous_const (y := s)).prodMk (continuous_id (X := Point 3))
    filter_upwards [hh.continuousAt.preimage_mem_nhds
      ((isClosed_tsupport H.val).isOpen_compl.mem_nhds hn)] with y hy
    have hz : atTime H s y = 0 := image_eq_zero_of_notMem_tsupport (f := H.val) hy
    rw [ambientZ,spinSignal_field,grad_add hψ hp]
    change gradient (atTime ψ s) y + atTime H s y • axis 2 + _ = _
    rw [hz,zero_smul,add_zero]
  have hd := ((ambientZ_regular S).slice s).differentiable (by simp) x
  have hs := symmetric_gradient (hψ.add hp).contDiffAt he
  exact hx (crossForce_zero hd hd hs hs)


def wallMoment (D : Domain 3) (p : Point 3) (A : Point 3 → Point 3) :=
  (∫ x, ⟪A x,field p x⟫ * ⟪D.normal x,A x⟫ ∂D.surface) / (Area.surfaceScale 3 : ℝ)

theorem impulse_torque (hp : p ∈ tangentMotions D field) (ht : t ∈ Icc a b) :
    (∫ x, ⟪impulse S (t,x),field p x⟫ ∂D.bulk) = wallMoment D p (Z S t) := by
  have hs := Z_solenoidal S ht
  have he := (field_rigid D p).crossForce_moment hs hs
  have h₁ : (∫ x, ⟪impulse S (t,x),field p x⟫ ∂D.bulk) =
      ∫ x, ⟪Domain.crossForce (Z S t) (Z S t) x,field p x⟫ ∂D.bulk :=
    integral_congr_ae ((ae_restrict_mem D.isOpen.measurableSet).mono fun x hx => by
      simp only [impulse_eq S ht hx])
  rw [h₁,wallMoment,eq_div_iff (NNReal.coe_pos.mpr (Area.surfaceScale_pos 3)).ne',mul_comm,he,
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [D.ae_boundary] with x hx
  simp only [show ⟪D.normal x,field p x⟫ = 0 from hp ⟨x,hx⟩]
  ring

def inputForce (ε : ℝ) (f : Fin 3 → Smooth (SpaceTime 3)) : Force 3 :=
  vectorForce f + ε⁻¹ • singleForce 2 (spinInjected B δ) + δ⁻¹ • impulse S

theorem inputForce_smooth (ε : ℝ) (f : Fin 3 → Smooth (SpaceTime 3)) :
    ContDiff ℝ ∞ (inputForce S ε f) :=
  ((vectorSmooth f).add (contDiff_const (c := ε⁻¹) |>.smul (singleForce_smooth 2 (spinInjected B δ)))).add
    ((contDiff_const (c := δ⁻¹)).smul (impulse_smooth S))

theorem inputForce_inside (ε : ℝ) (hf : ∀ i, Inside (I ×ˢ Q) (f i)) :
    HasCompactSupport (inputForce S ε f) ∧ tsupport (inputForce S ε f) ⊆ I ×ˢ Q := by
  obtain ⟨hF,hs⟩ := vectorInside hf
  obtain ⟨hG,hg⟩ := impulse_inside S
  have hh := spinInjected_inside B δ
  have hc : HasCompactSupport (singleForce 2 (spinInjected B δ)) := hh.1.of_isClosed_subset (isClosed_tsupport _) (singleForce_support 2 _)
  exact ⟨(hF.add (hc.smul_left (f := fun _ => ε⁻¹))).add (hG.smul_left (f := fun _ => δ⁻¹)),
    (tsupport_add _ _).trans (union_subset
      ((tsupport_add _ _).trans (union_subset hs
        ((tsupport_smul_subset_right (fun _ => ε⁻¹) _).trans
          ((singleForce_support 2 _).trans hh.2))))
      ((tsupport_smul_subset_right (fun _ => δ⁻¹) _).trans hg))⟩


theorem inputForce_torque (hp : p ∈ tangentMotions D field) (ht : t ∈ Icc a b)
    (ε : ℝ) (f : Fin 3 → Smooth (SpaceTime 3)) :
    moment D (components (inputForce_smooth S ε f)) t p =
      moment D f t p + δ⁻¹ * wallMoment D p (Z S t) := by
  have hf := moment_integrable D _ (assemble_slice f t).continuous.continuousOn p
  have hg := moment_integrable D (fun x => impulse S (t,x))
    ((impulse_smooth S).continuous.comp (continuous_const.prodMk continuous_id)).continuousOn p
  have h0 (x : Point 3) : ⟪axis 2,field p x⟫ = 0 := by
    rw [real_inner_comm,NavierStokes.Potential.inner_axis,field_apply]
    simp [axis,EuclideanSpace.single]
  rw [moment_apply]
  change (∫ x, ⟪inputForce S ε f (t,x),field p x⟫ ∂D.bulk) = _
  simp only [inputForce,Pi.add_apply,Pi.smul_apply,singleForce,inner_add_left,real_inner_smul_left,
    h0,mul_zero,add_zero]
  erw [integral_add hf (hg.const_mul _),integral_const_mul,impulse_torque S hp ht]
  rfl

def torqueFree (P : UnitTorque D Q p) (ε : ℝ) (f : Fin 3 → Smooth (SpaceTime 3)) :=
  P.correct (components (inputForce_smooth S ε f))

theorem torqueFree_inside (P : UnitTorque D Q p) (ε : ℝ)
    (hf : ∀ i, Inside (I ×ˢ Q) (f i)) :
    ∀ i, Inside (I ×ˢ Q) (torqueFree S P ε f i) := by
  obtain ⟨hc,hs⟩ := inputForce_inside S ε hf
  exact P.inside_correct (components_inside (inputForce_smooth S ε f) hc hs)

theorem torqueFree_eq (P : UnitTorque D Q p) (hp : p ∈ tangentMotions D field)
    (ht : t ∈ Icc a b) (ε : ℝ) (f : Fin 3 → Smooth (SpaceTime 3)) (x : Point 3) :
    assemble (torqueFree S P ε f) t x = inputForce S ε f (t,x) -
      (moment D f t p + δ⁻¹ * wallMoment D p (Z S t)) • P.P x := by
  rw [torqueFree,P.correct_eq,inputForce_torque S hp ht]
  rfl

end
end NavierStokes.Stress.Rotation
