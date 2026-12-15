module

public import NavierStokes.Three.ExteriorLayerC1
public import NavierStokes.Remainder.SlowForward
public import NavierStokes.Stress.OscLoad
import Mathlib.Tactic.Positivity

/-! # Smooth exterior repair amplitudes and the linear wall-layer residual -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace Distributions

namespace NavierStokes.Three

open Domain Stress Stress.External.Rigid Layers

variable {D : Domain 3} {Q : Set (Point 3)} {T : D.TubeWidth}
  {ι J : Type} {B C κ δ : ℝ}

namespace Exterior

variable (M : Exterior D Q ι) (T : D.TubeWidth)

theorem correction_smooth (j : ι × Bool) (θ : ℝ) :
    ContDiffOn ℝ ∞ (M.correction T j θ) (closure D.carrier) :=
  (T.repair_solenoidal (M.wall_load j).smooth.contDiffOn
    (M.wall_load j).flux).smooth.const_smul _

theorem correction_ambient (j : ι × Bool) :
    ∃ V : Point 3 → Point 3, ContDiff ℝ ∞ V ∧ HasCompactSupport V ∧
      ∀ θ : ℝ, EqOn (M.correction T j θ)
        (wave (M.n j.1) (-unit j.2 / root (M.n j.1)) θ • V) (closure D.carrier) := by
  obtain ⟨V,hs,hc,he⟩ := D.extend_closure (T.repair_solenoidal
    (M.wall_load j).smooth.contDiffOn (M.wall_load j).flux).smooth
  exact ⟨V,hs,hc,fun _ _ hx => congrArg (_ • ·) (he hx)⟩

variable {s t : ℝ}

theorem slice_bound (D : Domain 3) (G : Linear.Background 3) (s t : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ τ ∈ Icc s t, ∀ x ∈ closure D.carrier,
      ‖G.slice τ x‖ + ‖fderiv ℝ (G.slice τ) x‖ ≤ K := by
  have hs : ContDiff ℝ ∞ G.slice.uncurry := G.smooth
  let A := fun z : SpaceTime 3 => ‖G.slice z.1 z.2‖ + ‖fderiv ℝ (G.slice z.1) z.2‖
  have ha : Continuous A := hs.continuous.norm.add (Osc.spatial_smooth hs).continuous.norm
  obtain ⟨K,hK⟩ := (isCompact_Icc (a := s) (b := t) |>.prod D.compact_closure
    ).exists_bound_of_continuousOn ha.continuousOn
  refine ⟨max 0 K,le_max_left ..,fun τ hτ x hx => ?_⟩
  exact (Real.le_norm_self _).trans ((hK (τ,x) ⟨hτ,hx⟩).trans (le_max_right ..))

theorem layer_linear (G : Linear.Background 3)
    (hw : ∀ τ ∈ Icc s t, EqOn (G.slice τ) 0 (frontier D.carrier))
    (hC : 0 ≤ C) (κ : ℝ) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ {J : Type} [Fintype J] {j : ι × Bool} {c : FourierSum 3 J}
      {δ : ℝ} (R : M.oneResponse T s t j c δ C κ), δ ∈ Ioc 0 1 →
      ∀ τ ∈ Icc s t, ∀ x ∈ D.carrier,
        ‖R.L τ x‖ + ‖deriv (fun σ => R.L σ x) τ - D.vectorLaplace (R.L τ) x +
          Osc.mixed G.slice R.L τ x‖ ≤ H * envelope D κ δ x := by
  obtain ⟨K,hK,hb⟩ := slice_bound D G s t
  refine ⟨C+(C+(K*C+(C*(1+K)+C*(1+0)))),by positivity,?_⟩
  intro J _ j c δ R hδ τ ht x hx
  have hl := (LayerSize.response R ht hδ.1.le).size x hx
  have hk : ‖fderiv ℝ (G.slice τ) x (R.L τ x)‖ ≤ K*C * envelope D κ δ x := by
    rw [mul_assoc]
    exact ((fderiv ℝ (G.slice τ) x).le_opNorm _).trans (mul_le_mul
      ((le_add_of_nonneg_left (norm_nonneg _)).trans (hb τ ht x (subset_closure hx))) hl
      (norm_nonneg _) hK)
  have ho := R.transport τ ht K hK _ (G.slice_smooth τ) (hb τ ht)
    (fun y hy => by rw [hw τ ht hy,Pi.zero_apply,inner_zero_right,abs_zero]
                    exact mul_nonneg hK hδ.1.le) x hx
  have hz := R.transport τ ht 0 le_rfl (fun _ => 0) contDiff_const
    (by simp) (by simp) x hx
  rw [zero_add] at hz
  have htr : ‖fderiv ℝ (R.L τ) x (G.slice τ x)‖ ≤
      (C*(1+K)+C*(1+0))*envelope D κ δ x := by
    rw [add_mul]
    have h := (norm_sub_le _ _).trans (add_le_add ho hz)
    rwa [map_add,add_sub_cancel_right] at h
  rw [add_mul,add_mul C,add_mul (K*C),Osc.mixed]
  exact add_le_add hl ((norm_add_le _ _).trans (add_le_add (R.linear τ ht x hx)
    ((norm_add_le _ _).trans (add_le_add hk htr))))

end Exterior

end NavierStokes.Three
