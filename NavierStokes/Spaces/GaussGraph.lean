module

public import NavierStokes.Spaces.GaussChart
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# A wall graph over a transverse hyperplane
-/

@[expose] public section

open MeasureTheory Set Filter Submodule InnerProductSpace
open scoped RealInnerProductSpace ContDiff Topology

noncomputable section

namespace NavierStokes.Domain.Gauss

variable {d : ℕ} {n x : Point d} {D : Domain d} {ρ : Point d → ℝ}

structure Graph (D : Domain d) (n : Point d) where
  unit : ‖n‖ = 1
  patch : Set (Point d)
  base : Set (Plane n)
  F : Plane n → Point d
  open_patch : IsOpen patch
  open_base : IsOpen base
  smooth : ContDiffOn ℝ ∞ F base
  projected : MapsTo (proj n) patch base
  inverse : ∀ w ∈ base, proj n (F w) = w
  wall : MapsTo F base (frontier D.carrier)
  covers : patch ∩ frontier D.carrier ⊆ F '' base
  inside : ∀ y ∈ patch, y ∈ D.carrier ↔ ⟪n,y⟫ < ⟪n,F (proj n y)⟫
  jac : ∀ w ∈ base, (fderiv ℝ F w).toLinearMap.normDet * ⟪D.normal (F w),n⟫ = 1

theorem projected_deriv {F : Plane n → Point d} {w : Plane n} (hs : ContDiffAt ℝ ∞ F w)
    (he : (proj n ∘ F) =ᶠ[𝓝 w] id) (v : Plane n) :
    proj n (fderiv ℝ F w v) = v := by
  have h := he.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp w (proj n).differentiableAt (hs.differentiableAt (by simp)),
    ContinuousLinearMap.fderiv,fderiv_id] at h
  exact congrArg (fun A : Plane n →L[ℝ] Plane n => A v) h

theorem Graph.inj (G : Graph D n) : InjOn G.F G.base :=
  fun _ ha _ hb h => (G.inverse _ ha).symm.trans ((congrArg _ h).trans (G.inverse _ hb))

theorem Graph.inj_deriv (G : Graph D n) : ∀ w ∈ G.base, Function.Injective (fderiv ℝ G.F w) := by
  intro w hw
  have he : (proj n ∘ G.F) =ᶠ[𝓝 w] id := eventually_of_mem (G.open_base.mem_nhds hw) G.inverse
  exact (show Function.LeftInverse (proj n) (fderiv ℝ G.F w) from
    projected_deriv (G.smooth.contDiffAt (G.open_base.mem_nhds hw)) he).injective

theorem chart_jac {F : Plane n → Point d} {w : Plane n} (hn : ‖n‖ = 1)
    (hs : ContDiffAt ℝ ∞ F w) (he : (proj n ∘ F) =ᶠ[𝓝 w] id)
    (hρ : ContDiffAt ℝ ∞ ρ (F w)) (hz : (ρ ∘ F) =ᶠ[𝓝 w] (fun _ => 0))
    (hp : 0 < fderiv ℝ ρ (F w) n) (hw : F w ∈ frontier D.carrier)
    (hg : gradient ρ (F w) ≠ 0)
    (hN : D.normal (F w) = ‖gradient ρ (F w)‖⁻¹ • gradient ρ (F w)) :
    (fderiv ℝ F w).toLinearMap.normDet * ⟪D.normal (F w),n⟫ = 1 := by
  have hp' : 0 < ⟪D.normal (F w),n⟫ := by
    rw [hN,real_inner_smul_left,inner_gradient_left]
    exact mul_pos (inv_pos.mpr (norm_pos_iff.mpr hg)) hp
  refine graph_normDet hn (D.normal_unit hw) hp' _ (fun v => ⟪n,fderiv ℝ F w v⟫) ?_ ?_
  · intro v
    have H := split hn (fderiv ℝ F w v)
    rw [projected_deriv hs he v] at H
    exact H.symm
  · intro v
    have h := hz.fderiv_eq (𝕜 := ℝ)
    rw [fderiv_comp w (hρ.differentiableAt (by simp)) (hs.differentiableAt (by simp)),
      fderiv_fun_const] at h
    rw [hN,real_inner_smul_left,inner_gradient_left]
    have h' : fderiv ℝ ρ (F w) (fderiv ℝ F w v) = 0 :=
      congrArg (fun A : Plane n →L[ℝ] ℝ => A v) h
    change _ * fderiv ℝ ρ (F w) (fderiv ℝ F w v) = _
    rw [h',mul_zero]

theorem graph_exists (hx : x ∈ frontier D.carrier) (hn : ‖n‖ = 1)
    (hp : 0 < ⟪D.normal x,n⟫) : ∃ G : Graph D n, x ∈ G.patch := by
  obtain ⟨U,ρ,ho,hU,hs,hin,hb⟩ := D.charts x hx
  obtain ⟨hz,hg,hN⟩ := hb x ⟨hU,hx⟩
  rw [hN,real_inner_smul_left,inner_gradient_left] at hp
  have hp' := pos_of_mul_pos_right hp (inv_nonneg.mpr (norm_nonneg _))
  have hρ := hs.contDiffAt (ho.mem_nhds hU)
  obtain ⟨e,he,hxS,hsm⟩ := flatten_homeomorph hn hρ hp'
  obtain ⟨V,hV,hxV,hm⟩ := compare_height hn hρ hp'
  have h₀ : {y | 0 < fderiv ℝ ρ y n} ∈ 𝓝 x :=
    ((hρ.continuousAt_fderiv (by simp)).clm_apply continuousAt_const).preimage_mem_nhds
      (lt_mem_nhds hp')
  obtain ⟨W,hW,hW',hxW⟩ := mem_nhds_iff.mp h₀
  let S := U ∩ V ∩ W
  have hS : IsOpen S := (ho.inter hV).inter hW'
  have hx' : x ∈ S := ⟨⟨hU,hxV⟩,hxW⟩
  let F : Plane n → Point d := fun w => e.symm w.val
  let B : Set (Plane n) := Subtype.val ⁻¹' (e.target ∩ e.symm ⁻¹' S)
  have hB : IsOpen B := (e.isOpen_inter_preimage_symm hS).preimage continuous_subtype_val
  have hP (y) (hy : y ∈ e.source) (hz' : ρ y = 0) : F (proj n y) = y := by
    have hh : e y = (proj n y).val := by rw [he,flatten,line,hz',zero_smul,add_zero]
    unfold F
    rw [← hh,e.left_inv hy]
  have hZ (w) (hw : w ∈ B) : ρ (F w) = 0 ∧ proj n (F w) = w := by
    have H : e (F w) = w.val := e.right_inv hw.1
    rw [he,flatten] at H
    constructor
    · rw [← height_line hn (proj n (F w)) (ρ (F w)),H,perpendicular]
    · rw [← proj_line hn (proj n (F w)) (ρ (F w)),H]
      simpa [line] using proj_line hn w 0
  have hreg (w) (hw : w ∈ B) : ContDiffAt ℝ ∞ ρ (F w) := hs.contDiffAt (ho.mem_nhds hw.2.1.1)
  have hpos (w) (hw : w ∈ B) : 0 < fderiv ℝ ρ (F w) n := hW hw.2.2
  have hF (w) (hw : w ∈ B) : ContDiffAt ℝ ∞ F w :=
    (hsm _ hw.1 (hreg w hw) (hpos w hw)).comp w (Plane n).subtypeL.contDiff.contDiffAt
  have hwall (w) (hw : w ∈ B) : F w ∈ frontier D.carrier := by
    rw [D.isOpen.frontier_eq]
    refine ⟨?_, fun hy => ((hin _ hw.2.1.1).mp hy).ne (hZ w hw).1⟩
    by_contra hy
    have hmin : IsLocalMin ρ (F w) := by
      filter_upwards [ho.mem_nhds hw.2.1.1,isClosed_closure.isOpen_compl.mem_nhds hy] with y h₁ h₂
      rw [(hZ w hw).1]
      exact le_of_not_gt fun h => h₂ (subset_closure ((hin y h₁).mpr h))
    have H := hpos w hw
    rw [hmin.fderiv_eq_zero] at H
    exact lt_irrefl 0 H
  let P := (S ∩ e.source) ∩ proj n ⁻¹' B
  have hxB : proj n x ∈ B := by
    have hh : e x = (proj n x).val := by rw [he,flatten,line,hz,zero_smul,add_zero]
    exact ⟨hh ▸ e.map_source hxS,show F (proj n x) ∈ S by rwa [hP x hxS hz]⟩
  refine ⟨⟨hn,P,B,F,(hS.inter e.open_source).inter (hB.preimage (proj n).continuous),
    hB,fun w hw => (hF w hw).contDiffWithinAt, fun _ hy => hy.2,fun w hw => (hZ w hw).2,
    fun _ hw => hwall _ hw,?_,?_,?_⟩,⟨⟨hx',hxS⟩,hxB⟩⟩
  · intro y hy
    exact ⟨_,hy.1.2,hP _ hy.1.1.2 (hb y ⟨hy.1.1.1.1.1,hy.2⟩).1⟩
  · intro y hy
    have h := hm y hy.1.1.1.2 (F (proj n y)) hy.2.2.1.2 (hZ _ hy.2).2.symm
    rw [(hZ _ hy.2).1] at h
    exact (hin _ hy.1.1.1.1).trans h
  · intro w hw
    have hh := hb (F w) ⟨hw.2.1.1,hwall w hw⟩
    exact chart_jac hn (hF w hw) (eventually_of_mem (hB.mem_nhds hw) fun v hv => (hZ v hv).2)
      (hreg w hw) (eventually_of_mem (hB.mem_nhds hw) fun v hv => (hZ v hv).1)
      (hpos w hw) (hwall w hw) hh.2.1 hh.2.2

end NavierStokes.Domain.Gauss
