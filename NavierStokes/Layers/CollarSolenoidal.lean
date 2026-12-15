module

public import NavierStokes.Layers.CollarIntegral

/-! # The solenoidal layer and its trace at the wall -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

namespace NavierStokes.Domain

variable {d : ℕ} {D : Domain d} {δ r : ℝ} {y x : Point d}

namespace TailProfile

variable (P : D.TailProfile)

def scaleField (δ r : ℝ) := P.field (r/δ)

def scaleNormal (δ r : ℝ) (y : Point d) := δ * P.Q (r/δ) y

theorem scaleField_smooth (δ : ℝ) : ContDiff ℝ ∞ (P.scaleField δ).uncurry :=
  P.smooth.comp ((contDiff_fst.div_const δ).prodMk contDiff_snd)

theorem scaleNormal_smooth (δ : ℝ) : ContDiff ℝ ∞ (P.scaleNormal δ).uncurry :=
  contDiff_const.mul (P.Q_smooth.comp ((contDiff_fst.div_const δ).prodMk contDiff_snd))

theorem scale_div (hδ : 0 < δ) (hr : 0 < r) (hy : y ∈ frontier D.carrier) :
    D.surfaceDiv (P.scaleField δ r) y + deriv (fun s => P.scaleNormal δ s y) r = 0 := by
  have hd : HasDerivAt (fun t => P.scaleNormal δ t y)
      (δ * (-D.surfaceDiv (P.field (r/δ)) y * (1/δ))) r :=
    ((P.Q_deriv (div_pos hr hδ) hy).comp (h₂ := fun s => P.Q s y) (h := fun x => x/δ) r ((hasDerivAt_id' r).div_const δ)).const_mul δ
  rw [hd.deriv,scaleField]
  field_simp
  ring

end TailProfile

namespace TubeWidth

variable (T : D.TubeWidth) (P : D.TailProfile)

def scaled (δ : ℝ) :=
  T.combine ((T.truncate P δ).scaleField δ) ((T.truncate P δ).scaleNormal δ)

def solenoidal (δ : ℝ) := T.extend (T.scaled P δ)

theorem scaled_capped (hδ : 0 < δ) : T.Capped (T.scaled P δ) := by
  intro r _ hr y _
  have h := T.truncate_off P δ (z := r/δ) (by rwa [mul_div_cancel₀ _ hδ.ne'])
  simp [scaled,combine,TailProfile.scaleField,TailProfile.scaleNormal,h.1,h.2.2]

theorem solenoidal_smooth (hδ : 0 < δ) : ContDiff ℝ ∞ (T.solenoidal P δ) :=
  T.extend_smooth (T.scaled_capped P hδ) fun _ _ _ hy => T.combine_smooth hy
    ((T.truncate P δ).scaleField_smooth δ).contDiffAt
    ((T.truncate P δ).scaleNormal_smooth δ).contDiffAt

theorem solenoidal_compact (hδ : 0 < δ) : HasCompactSupport (T.solenoidal P δ) :=
  T.extend_compact (T.scaled_capped P hδ)

theorem solenoidal_eval (δ : ℝ) (hr : |r| < T.radius) (hy : y ∈ frontier D.carrier) :
    T.solenoidal P δ (D.tubePoint r y) =
      T.piola r y ((T.truncate P δ).field (r/δ) y) +
      (T.jac r y)⁻¹ • (δ * (T.truncate P δ).Q (r/δ) y) • T.inward y := by
  rw [solenoidal,(T.extend_eq _ (T.tubePoint_mem hr hy)).self_of_nhds,
    scaled,T.layer_combine _ _ hr hy]
  rfl

theorem solenoidal_wall (δ : ℝ) (hy : y ∈ frontier D.carrier) :
    T.solenoidal P δ y = P.field 0 y + (δ * P.Q 0 y) • T.inward y := by
  rw [solenoidal,T.extend_wall _ hy,scaled,combine,TailProfile.scaleField,
    TailProfile.scaleNormal,zero_div,T.truncate_zero,T.truncate_Q_zero]

theorem solenoidal_normal (δ : ℝ) (hy : y ∈ frontier D.carrier) :
    ⟪T.inward y,T.solenoidal P δ y⟫ = δ * P.Q 0 y := by
  rw [T.solenoidal_wall P δ hy,inner_add_right,real_inner_smul_right,
    T.inward_self (T.wall_subset hy),T.inward_wall hy,inner_neg_left,
    P.tangent 0 le_rfl y hy,neg_zero,zero_add,mul_one]

theorem solenoidal_div (hδ : 0 < δ) (hx : x ∈ D.carrier) :
    Piola.div (T.solenoidal P δ) x = 0 := by
  by_cases h : x ∈ T.tube
  · rw [Piola.div,solenoidal,(T.extend_eq _ h).fderiv_eq,← Piola.div,scaled]
    obtain ⟨⟨r,y⟩,hr,hy,rfl⟩ := h
    have hr' : 0 < r := (T.tubePoint_inside hr hy).mp hx
    have ht : ∀ᶠ s in 𝓝 r, ⟪D.normal y,(T.truncate P δ).scaleField δ s y⟫ = 0 :=
      (lt_mem_nhds hr').mono fun s hs =>
        (T.truncate P δ).tangent _ (div_pos hs hδ).le _ hy
    rw [T.div_piola hr hy ((T.truncate P δ).scaleField_smooth δ).contDiffAt
      ((T.truncate P δ).scaleNormal_smooth δ).contDiffAt ht,
      (T.truncate P δ).scale_div hδ hr' hy,mul_zero]
  rw [Piola.div,solenoidal,
    (T.extend_vanish (T.scaled_capped P hδ) (fun h' => h (T.core_subset h'))).fderiv_eq,
    fderiv_fun_const,Pi.zero_apply,map_zero]

end TubeWidth
end NavierStokes.Domain
