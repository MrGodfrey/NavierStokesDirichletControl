module

public import NavierStokes.Stress.SpinNormal
public import NavierStokes.Stress.Torque

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ContDiff RealInnerProductSpace Distributions

noncomputable section

namespace NavierStokes.Stress.External.Rigid

open Domain NavierStokes.Potential

variable {D : Domain 3} {p : Point 3} {f g : Point 3 → ℝ} {H J : 𝓓(D.region, ℝ)}

/-- Flux data for the harmonic correction to a real component. -/
structure WallLoad (D : Domain 3) (q : Point 3 → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ q
  flux : (∫ x, q x ∂D.surface) = 0

def mix (D : Domain 3) (a b : ℝ) (f g : Point 3 → ℝ) (x : Point 3) : ℝ :=
  a * D.surfaceDiv (gradient f) x + b * D.surfaceDiv (gradient g) x

theorem WaveRep.load (h : WaveRep D H f) (k : WaveRep D J g) (a b : ℝ) :
    WallLoad D (mix D a b f g) := by
  have hf := D.surfaceDiv_smooth (grad_regular h.regular)
  have hg := D.surfaceDiv_smooth (grad_regular k.regular)
  refine ⟨(contDiff_const.mul hf).add (contDiff_const.mul hg),?_⟩
  unfold mix
  rw [integral_add (wallIntegral (continuous_const.fun_mul hf.continuous))
    (wallIntegral (continuous_const.fun_mul hg.continuous)),
    integral_const_mul,integral_const_mul,
    integral_surfaceDiv (grad_regular h.regular) h.wall.tangent,
    integral_surfaceDiv (grad_regular k.regular) k.wall.tangent,mul_zero,mul_zero,zero_add]

variable (T : D.TubeWidth) {q : Point 3 → ℝ}

def component (H : 𝓓(D.region, ℝ)) (q : Point 3 → ℝ) : Point 3 → Point 3 :=
  D.carrier.indicator (Domain.crossForce (D.waveVelocity (axis 2) H) (T.repair q))

theorem component_compact (H : 𝓓(D.region, ℝ)) (hq : WallLoad D q) :
    ContDiff ℝ ∞ (component T H q) ∧ HasCompactSupport (component T H q) ∧
    tsupport (component T H q) ⊆ tsupport H := by
  have ha := D.waveVelocity_potential (axis 2) H
  have hb := T.repair_solenoidal hq.smooth.contDiffOn hq.flux
  exact crossForce_compact H.hasCompactSupport H.tsupport_subset ha.smooth hb.smooth
    ha.gradientOutside ⟨T.harmonic q,T.harmonic_smooth hq.smooth.contDiffOn,
      fun _ hx => (T.harmonic_gradient hq.smooth.contDiffOn hx.1).symm⟩

theorem component_wall (h : WaveRep D H f) (hq : WallLoad D q)
    (hp : p ∈ tangentMotions D field) :
    (Area.surfaceScale 3 : ℝ) * (∫ x, ⟪component T H q x,field p x⟫ ∂D.bulk) =
      1/2 * ∫ x, act p f x * q x ∂D.surface := by
  have ha := D.waveVelocity_potential (axis 2) H
  have hb := T.repair_solenoidal hq.smooth.contDiffOn hq.flux
  have he : (∫ x, ⟪component T H q x,field p x⟫ ∂D.bulk) =
      ∫ x, ⟪Domain.crossForce (D.waveVelocity (axis 2) H) (T.repair q) x,field p x⟫ ∂D.bulk := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem D.isOpen.measurableSet] with x hx
    rw [component,indicator_of_mem hx]
  rw [he,(field_rigid D p).crossForce_moment ha.solenoidal hb]
  congr 1
  apply integral_congr_ae
  filter_upwards [D.ae_boundary] with x hx
  rw [ha.tangent x hx,T.repair_normal hq.smooth.contDiffOn hx,
    show ⟪D.normal x,field p x⟫ = 0 from hp ⟨x,hx⟩,h.boundary hx,
    inner_gradient_left,mul_zero,mul_zero,zero_add,sub_zero];rfl

def pairing (D : Domain 3) (p : Point 3) (f g : Point 3 → ℝ) :=
  ∫ x, act p f x * D.surfaceDiv (gradient g) x ∂D.surface

theorem component_mix (h : WaveRep D H f) (k : WaveRep D J g)
    (hp : p ∈ tangentMotions D field) (a b : ℝ) :
    (Area.surfaceScale 3 : ℝ) * (∫ x, ⟪component T H (mix D a b f g) x,field p x⟫ ∂D.bulk) =
      1/2 * (b * pairing D p f g) := by
  rw [component_wall T h (h.load k a b) hp]
  have hi := (act_smooth p h.regular).continuous
  have hf := (D.surfaceDiv_smooth (grad_regular h.regular)).continuous
  have hg := (D.surfaceDiv_smooth (grad_regular k.regular)).continuous
  simp only [mix,mul_add,mul_left_comm (act p f _)]
  rw [integral_add (wallIntegral (continuous_const.fun_mul (hi.fun_mul hf)))
    (wallIntegral (continuous_const.fun_mul (hi.fun_mul hg))),integral_const_mul,
    integral_const_mul,mixed_zero hp h.regular h.wall,mul_zero,zero_add]
  rfl

end NavierStokes.Stress.External.Rigid
