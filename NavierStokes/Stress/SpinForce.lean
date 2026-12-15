module

public import NavierStokes.Stress.SpinRepair

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ContDiff RealInnerProductSpace Distributions

noncomputable section

namespace NavierStokes.Stress.External.Rigid

open Domain NavierStokes.Potential

variable {D : Domain 3} {p : Point 3} {f g : Point 3 → ℝ} {H J : 𝓓(D.region, ℝ)}

open Torque

def realFlux (D : Domain 3) (n : ℕ) (f g : Point 3 → ℝ) :=
  mix D (-(denom n)⁻¹) (-(denom n)⁻¹) f g

def imagFlux (D : Domain 3) (n : ℕ) (f g : Point 3 → ℝ) :=
  mix D (-(denom n)⁻¹) (denom n)⁻¹ g f

theorem flux_complex (D : Domain 3) {n : ℕ} (hn : 0 < n)
    (f g : Point 3 → ℝ) (x : Point 3) :
    (⟨realFlux D n f g x,imagFlux D n f g x⟩ : ℂ) =
      -(⟨D.surfaceDiv (gradient f) x,D.surfaceDiv (gradient g) x⟩ : ℂ) / mu n := by
  rw [div_eq_mul_inv,mu_inv hn]
  apply Complex.ext <;>
    simp [realFlux,imagFlux,mix,Complex.div_ofReal_re,Complex.div_ofReal_im] <;>
    rw [div_eq_mul_inv] <;> ring

variable (T : D.TubeWidth)

theorem repair_complex (h : WaveRep D H f) (k : WaveRep D J g)
    {n : ℕ} (hn : 0 < n) {x : Point 3} (hx : x ∈ frontier D.carrier) :
    (⟨⟪D.normal x,T.repair (realFlux D n f g) x⟫,
      ⟪D.normal x,T.repair (imagFlux D n f g) x⟫⟩ : ℂ) =
      -(⟨D.surfaceDiv (gradient f) x,D.surfaceDiv (gradient g) x⟩ : ℂ) / mu n := by
  rw [← flux_complex D hn]
  unfold realFlux imagFlux
  rw [T.repair_normal (h.load k _ _).smooth.contDiffOn hx,
    T.repair_normal (k.load h _ _).smooth.contDiffOn hx]

/-- The full pressure-corrected first-order force (DE), extended by zero. -/
def firstForce (n : ℕ) (H J : 𝓓(D.region, ℝ)) (f g : Point 3 → ℝ) :=
  component T H (realFlux D n f g) + component T J (imagFlux D n f g)

theorem firstForce_compact (n : ℕ) (h : WaveRep D H f) (k : WaveRep D J g) :
    ContDiff ℝ ∞ (firstForce T n H J f g) ∧ HasCompactSupport (firstForce T n H J f g) ∧
    tsupport (firstForce T n H J f g) ⊆ tsupport H ∪ tsupport J := by
  have hr : WallLoad D (realFlux D n f g) := h.load k _ _
  have hi : WallLoad D (imagFlux D n f g) := k.load h _ _
  obtain ⟨hs,hc,hu⟩ := component_compact T H hr
  obtain ⟨hs',hc',hu'⟩ := component_compact T J hi
  exact ⟨hs.add hs',hc.add hc',(tsupport_add _ _).trans (union_subset_union hu hu')⟩

theorem firstForce_moment (n : ℕ) (h : WaveRep D H f) (k : WaveRep D J g)
    (hp : p ∈ tangentMotions D field) :
    (Area.surfaceScale 3 : ℝ) * (∫ x, ⟪firstForce T n H J f g x,field p x⟫ ∂D.bulk) =
      (denom n)⁻¹ * pairing D p g f := by
  have hr : WallLoad D (realFlux D n f g) := h.load k _ _
  have hi : WallLoad D (imagFlux D n f g) := k.load h _ _
  have hu := moment_integrable D _ (component_compact T H hr).1.continuous.continuousOn p
  have hv := moment_integrable D _ (component_compact T J hi).1.continuous.continuousOn p
  have he : pairing D p f g = -pairing D p g f :=
    mixed_skew hp h.regular k.regular h.wall k.wall
  simp only [firstForce,Pi.add_apply,inner_add_left]
  rw [integral_add hu hv,mul_add,realFlux,imagFlux,component_mix T h k hp,
    component_mix T k h hp,he]
  ring

theorem firstForce_real (n : ℕ) (h : WaveRep D H f) (hp : p ∈ tangentMotions D field) :
    (∫ x, ⟪firstForce T n H 0 f 0 x,field p x⟫ ∂D.bulk) = 0 := by
  have h0 : WaveRep D 0 0 := by simpa using h.scale 0
  apply mul_left_cancel₀ (NNReal.coe_pos.mpr (Area.surfaceScale_pos 3)).ne'
  rw [firstForce_moment T n h h0 hp]
  simp [pairing,act]

theorem pairing_spin (h : WaveRep D H f) (hp : p ∈ tangentMotions D field) (a : ℝ) :
    pairing D p (a • act p f) f = a * spinEnergy D p f := by
  have ha := h.spin hp
  have he : pairing D p (act p f) f = spinEnergy D p f := by
    rw [pairing,mixed_skew hp ha.regular h.regular ha.wall h.wall,
      surface_green ha.regular (grad_regular ha.regular) ha.wall.tangent,neg_neg,spinEnergy]
    apply integral_congr_ae
    refine ae_of_all _ fun x => ?_
    dsimp only
    rw [← inner_gradient_left,real_inner_self_eq_norm_sq]
  rw [← he,pairing,pairing,← integral_const_mul]
  apply integral_congr_ae
  refine ae_of_all _ fun x => ?_
  dsimp only
  rw [act,fderiv_const_smul (ha.regular.differentiable (by simp) x),smul_apply,smul_eq_mul,mul_assoc]
  rfl

theorem firstForce_spin (n : ℕ) (h : WaveRep D H f) (hp : p ∈ tangentMotions D field) (a : ℝ) :
    (Area.surfaceScale 3 : ℝ) * (∫ x, ⟪firstForce T n H (a • spinInput p H) f
      (a • act p f) x,field p x⟫ ∂D.bulk) = (denom n)⁻¹ * (a * spinEnergy D p f) := by
  rw [firstForce_moment T n h ((h.spin hp).scale a) hp,pairing_spin h hp]

end NavierStokes.Stress.External.Rigid
