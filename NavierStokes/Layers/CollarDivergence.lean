module

public import NavierStokes.Layers.CollarSurface

/-! # The collar Piola formula, equation (piola) in §3.1 -/

@[expose] public section
noncomputable section

open Set Filter
open scoped RealInnerProductSpace ContDiff Topology

namespace NavierStokes.Domain.TubeWidth

variable {d : ℕ} {D : Domain d} (T : D.TubeWidth) {y : Point d} {r : ℝ}
  {b : ℝ → Point d → Point d} {h : ℝ → Point d → ℝ}

def combine (b : ℝ → Point d → Point d) (h : ℝ → Point d → ℝ) (r : ℝ) (y : Point d) :=
  b r y + h r y • T.inward y

theorem combine_smooth (hy : y ∈ frontier D.carrier)
    (hb : ContDiffAt ℝ ∞ b.uncurry (r,y)) (hh : ContDiffAt ℝ ∞ h.uncurry (r,y)) :
    ContDiffAt ℝ ∞ (T.combine b h).uncurry (r,y) :=
  hb.add (hh.smul ((T.inward_smooth (T.wall_subset hy)).comp (f := Prod.snd) (r,y) contDiffAt_snd))

theorem layer_combine (b : ℝ → Point d → Point d) (h : ℝ → Point d → ℝ)
    (hr : |r| < T.radius) (hy : y ∈ frontier D.carrier) :
    T.layer (T.combine b h) 0 (D.tubePoint r y) =
      T.piola r y (b r y) + (T.jac r y)⁻¹ • h r y • T.inward y := by
  rw [T.layer_eval _ _ hr hy,zero_add,combine,map_add,map_smul,piola,smul_apply,smul_apply,
    T.matrix_normal _ (T.wall_subset hy),smul_comm]

theorem radial_tangent (hy : y ∈ frontier D.carrier)
    (hb : ContDiffAt ℝ ∞ b.uncurry (r,y))
    (ht : ∀ᶠ s in 𝓝 r, ⟪D.normal y,b s y⟫ = 0) :
    ⟪T.inward y,deriv (fun s => b s y) r⟫ = 0 := by
  rw [T.inward_wall hy,inner_neg_left,neg_eq_zero]
  have hd : DifferentiableAt ℝ (fun s => b s y) r :=
    (hb.comp (f := fun s => (s,y)) r
      (contDiffAt_id.prodMk (contDiffAt_const (c := y)))).differentiableAt (by simp)
  have h₁ := (innerSL ℝ (D.normal y)).hasFDerivAt.comp_hasDerivAt r hd.hasDerivAt
  exact h₁.unique ((hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq ht)

theorem div_sample_tangent (hy : y ∈ frontier D.carrier)
    (hb : ContDiffAt ℝ ∞ b.uncurry (r,y))
    (ht : ∀ᶠ s in 𝓝 r, ⟪D.normal y,b s y⟫ = 0) :
    Piola.div (T.sample b r) y = D.surfaceDiv (b r) y := by
  rw [Piola.div,T.sample_deriv hy hb,map_add,Piola.tr_smulRight,
    T.depth_deriv (T.wall_subset hy),T.radial_tangent hy hb ht,add_zero,D.surfaceDiv_eq _ hy]

theorem sample_normal (hy : y ∈ frontier D.carrier)
    (hh : ContDiffAt ℝ ∞ h.uncurry (r,y)) :
    fderiv ℝ (T.sample h r) y (T.inward y) = deriv (fun t => h t y) r := by
  have hx := T.wall_subset hy
  have hp : wallProjection (D.normal y) (T.inward y) = 0 := by
    rw [T.inward_wall hy,wallProjection_apply,inner_neg_right,real_inner_self_eq_norm_sq,
      D.normal_unit hy]
    simp
  rw [T.sample_deriv hy hh,add_apply,ContinuousLinearMap.comp_apply,hp,map_zero,
    zero_add,ContinuousLinearMap.smulRight_apply,T.depth_deriv hx,T.inward_self hx,one_smul]

theorem div_sample_combine (hy : y ∈ frontier D.carrier)
    (hb : ContDiffAt ℝ ∞ b.uncurry (r,y)) (hh : ContDiffAt ℝ ∞ h.uncurry (r,y))
    (ht : ∀ᶠ s in 𝓝 r, ⟪D.normal y,b s y⟫ = 0) :
    Piola.div (T.sample (T.combine b h) r) y =
      D.surfaceDiv (b r) y + (h r y * Piola.div T.inward y + deriv (fun t => h t y) r) := by
  have hx := T.wall_subset hy
  have he : T.sample (T.combine b h) r =ᶠ[𝓝 y] fun z =>
      T.sample b r z + T.sample h r z • T.inward z := by
    filter_upwards [T.isOpen_tube.eventually_mem hx] with z hz
    simp only [sample,combine,inward,T.foot_wall (T.foot_mem hz)]
  have hd := (T.inward_smooth hx).differentiableAt (by simp)
  have hb' := (T.sample_smooth (a := r) (W := b) hx
    (by rwa [T.depth_wall hy,add_zero,T.foot_wall hy])).differentiableAt (by simp)
  have hh' := (T.sample_smooth (a := r) (W := h) hx
    (by rwa [T.depth_wall hy,add_zero,T.foot_wall hy])).differentiableAt (by simp)
  rw [← T.div_sample_tangent hy hb ht]
  unfold Piola.div
  rw [he.fderiv_eq,fderiv_fun_add hb' (show DifferentiableAt ℝ
    (fun z => T.sample h r z • T.inward z) y from hh'.smul hd),
    fderiv_fun_smul hh' hd,map_add,map_add,map_smul,smul_eq_mul,
    T.sample_wall _ _ hy,Piola.tr_smulRight,T.sample_normal hy hh]

/-- The divergence of the Piola field, with the inward normal convention. -/
theorem div_piola (hr : |r| < T.radius) (hy : y ∈ frontier D.carrier)
    (hb : ContDiffAt ℝ ∞ b.uncurry (r,y)) (hh : ContDiffAt ℝ ∞ h.uncurry (r,y))
    (ht : ∀ᶠ s in 𝓝 r, ⟪D.normal y,b s y⟫ = 0) :
    Piola.div (T.layer (T.combine b h) 0) (D.tubePoint r y) =
      (T.jac r y)⁻¹ * (D.surfaceDiv (b r) y + deriv (fun t => h t y) r) := by
  have hw := T.combine_smooth hy hb hh
  have he := T.div_layer_at hy hw
  have hn : ⟪T.inward y,T.combine b h r y⟫ = h r y := by
    rw [combine,inner_add_right,real_inner_smul_right,T.inward_self (T.wall_subset hy),
      T.inward_wall hy,inner_neg_left,ht.self_of_nhds]
    simp
  rw [hn,T.div_sample_combine hy hb hh ht] at he
  apply mul_left_cancel₀ (T.jac_wall_pos hr hy).ne'
  rw [T.div_layer_wall hr hy hw,← mul_assoc,mul_inv_cancel₀ (T.jac_wall_pos hr hy).ne',one_mul]
  linarith

end NavierStokes.Domain.TubeWidth
