module

public import NavierStokes.BoundaryDirection.InnerControl
import Mathlib.Tactic.Ring

@[expose] public section

open Set Filter Topology
open scoped RealInnerProductSpace ContDiff
noncomputable section

namespace NavierStokes.BoundaryDirection

open Domain Linear Layers NormalWave

variable {d : ℕ} {D : Domain d} {T : D.TubeWidth} {J : Set ℝ} {K : Set (Point d)}
    {k : ℕ} {B M δ c H L : ℝ} {U : SpaceTime d → Point d} {ι : Type} [Fintype ι]
    {v : ι → Driver D J K} {x : Point d} {F G : SpaceTime d → Point d} {f : Profile}


namespace InnerControl

def Single (T : D.TubeWidth) (f : Profile) (p : ℝ × ℝ) : Prop :=
  ∀ {J : Set ℝ} {B : ℝ} {F : SpaceTime d → Point d},
    0 ≤ B → Tangent D J 3 F B → ∀ δ ∈ Ioc (0:ℝ) 1,
      InnerControl D δ p.2 (p.1*B) (packet T F f δ)

theorem single (T : D.TubeWidth) (hf : Cell f) : ∀ᶠ p in rates, Single T f p := by
  obtain ⟨C,c,hC,hc,h⟩ := T.moving_ordered_bound hf
  obtain ⟨R,hR,hr⟩ := T.moving_strong_bound hf
  filter_upwards [rates_large (C+C+R),rates_small hc,rates_pos] with p hp hq hpos
  rintro J B F hB ha δ hδ
  have hr' := hr (A := sectionAt F) ha.smooth hB ha.bound δ hδ
  have hle : R*B*δ⁻¹^2 ≤ p.1*B*δ⁻¹^2 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hB) (sq_nonneg _)
  have ho (t) {x : Point d} (hx : x ∉ T.core) :
      sectionAt (packet T F f δ) t =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [T.core_compact.isClosed.isOpen_compl.eventually_mem hx] with y hy
    exact (T.moving_ordered (A := sectionAt F) (isCompact_singleton (x := t))
      ha.smooth ha.tangent hf).off δ t y hy
  have henv (s : T.Sample univ) :
      C*B*Real.exp (-c*s.z) ≤ C*B*envelope D p.2 s.δ s.x := by
    have h₀ : major (C,c) s.z ≤ C * envelope D p.2 s.δ s.x :=
      (major_mono (a := (C,c)) (b := (C,p.2)) s.zpos.le hC le_rfl hq).trans
        (s.envelope_le (p := (C,p.2)) hC hpos)
    rw [mul_right_comm,mul_right_comm C B]
    exact mul_le_mul_of_nonneg_right h₀ hB
  have h₀ : 0 ≤ p.1 := by linarith
  have hi := inv_nonneg.mpr hδ.1.le
  refine ⟨(packet_active T ha hf δ).1,?_,?_,fun t x hx => ((hr' t x hx).1).mono hle,
    fun t x hx => (hr' t x hx).2.trans hle⟩
  · intro t x hx
    by_cases hy : x ∈ T.core
    · let s : T.Sample univ := ⟨δ,t,x,hδ.1,hδ.2,mem_univ _,hx,hy⟩
      have hb := h (A := sectionAt F) ha.smooth hB (ha.lower (by decide : 2 ≤ 3)).bound ha.tangent s
      exact (hb.1.trans (henv s)).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith) hB) (Real.exp_pos _).le)
    change ‖sectionAt (packet T F f δ) t x‖ ≤ _
    rw [(ho t hy).self_of_nhds,norm_zero]
    exact mul_nonneg (mul_nonneg h₀ hB) (Real.exp_pos _).le
  intro t x hx
  have hnon := mul_nonneg (mul_nonneg (mul_nonneg h₀ hB) hi) (Real.exp_pos
    (-p.2 * Metric.infDist x (frontier D.carrier) / δ)).le
  by_cases hy : x ∈ T.core
  · let s : T.Sample univ := ⟨δ,t,x,hδ.1,hδ.2,mem_univ _,hx,hy⟩
    obtain ⟨_,_,h₁,h₂,he⟩ := h (A := sectionAt F) ha.smooth hB
      (ha.lower (by decide : 2 ≤ 3)).bound ha.tangent s
    apply ContinuousLinearMap.opNorm_le_bound _ hnon
    intro w
    apply (congrArg norm (he w)).trans_le
    apply (norm_add_le _ _).trans
    apply le_trans _ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (show C+C ≤ p.1 by linarith) hB) hi) (Real.exp_pos _).le) (norm_nonneg w))
    rw [add_mul,add_mul,add_mul,add_mul]
    apply add_le_add
    · apply (ContinuousLinearMap.le_opNorm _ _).trans
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      apply (h₁.trans (henv s)).trans
      exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (mul_nonneg hC hB)
        ((one_le_inv₀ hδ.1).mpr hδ.2)) (Real.exp_pos _).le
    rw [norm_smul,norm_mul,Real.norm_of_nonneg hi]
    have hw : ‖⟪T.inward x,w⟫‖ ≤ ‖T.inward x‖ * ‖w‖ := norm_inner_le_norm (T.inward x) w
    rw [T.inward_norm s.tube,one_mul] at hw
    apply (mul_le_mul (mul_le_mul_of_nonneg_left hw hi) (h₂.trans (henv s)) (norm_nonneg _)
      (mul_nonneg hi (norm_nonneg _))).trans
    change δ⁻¹ * ‖w‖ * (C*B*envelope D p.2 δ x) ≤ _
    exact le_of_eq (by unfold envelope; ring)
  rw [(ho t hy).fderiv_eq,fderiv_const_apply,norm_zero]
  exact hnon

end InnerControl

end NavierStokes.BoundaryDirection
