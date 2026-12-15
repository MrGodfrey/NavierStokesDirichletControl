module

public import NavierStokes.Spaces.Surface
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Linarith

/-!
# Inward coordinate rays

Choose an orthonormal frame whose positive axes all make the same
acute angle with the outward normal. Locally, going down any of these
coordinate axes from an interior point stays inside whenever both
endpoints are in the patch.
-/

@[expose] public section

open Set Filter MeasureTheory InnerProductSpace Submodule
open scoped ContDiff RealInnerProductSpace Topology

noncomputable section

namespace NavierStokes.Domain

variable {d : ℕ} {D : Domain d} {x : Point d}

theorem acute_frame [NeZero d] {v : Point d} (hv : v ≠ 0) :
    ∃ (R : Point d ≃ₗᵢ[ℝ] Point d) (a : ℝ), 0 < a ∧ ∀ i, ⟪v,R (axis i)⟫ = a := by
  let w : Point d := WithLp.toLp 2 fun _ => (1 : ℝ)
  have hw : w ≠ 0 := by
    intro h
    have H := congrArg (fun y : Point d => y (0 : Fin d)) h
    exact one_ne_zero (α := ℝ) H
  let a := ‖v‖ / ‖w‖
  have ha : 0 < a := div_pos (norm_pos_iff.mpr hv) (norm_pos_iff.mpr hw)
  have he : ‖a • w‖ = ‖v‖ := by
    rw [norm_smul,Real.norm_of_nonneg ha.le]
    exact div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hw)
  let R := (ℝ ∙ (a • w - v))ᗮ.reflection
  have hR : R (a • w) = v := reflection_sub he
  refine ⟨R,a,ha,?_⟩
  intro i
  calc
    _ = ⟪R (a • w),R (axis i)⟫ := congrArg (fun b => ⟪b,R (axis i)⟫) hR.symm
    _ = a := by
      rw [R.inner_map_map,real_inner_smul_left,axis,EuclideanSpace.inner_single_right]
      simp [w]

def GridPatch (D : Domain d) (U : Set (Point d)) : Prop :=
  ∃ R : Point d ≃ₗᵢ[ℝ] Point d, ∀ y ∈ D.carrier ∩ U, ∀ z ∈ U, ∀ (i : Fin d) (t : ℝ),
    0 ≤ t → y-z = t • R (axis i) → z ∈ D.carrier

theorem gridPatch_exists [NeZero d] (hx : x ∈ closure D.carrier) :
    ∃ U : Set (Point d), IsOpen U ∧ x ∈ U ∧ D.GridPatch U := by
  by_cases h : x ∈ D.carrier
  · exact ⟨D.carrier,D.isOpen,h,LinearIsometryEquiv.refl ℝ _,fun _ _ _ hz _ _ _ _ => hz⟩
  have hx' : x ∈ frontier D.carrier := ⟨hx,by rwa [D.isOpen.interior_eq]⟩
  obtain ⟨U,ρ,ho,hU,hs,hD,hb⟩ := D.charts x hx'
  obtain ⟨_,hg,_⟩ := hb x ⟨hU,hx'⟩
  obtain ⟨R,a,ha,hR⟩ := acute_frame hg
  have hF := (hs.contDiffAt (ho.mem_nhds hU)).hasStrictFDerivAt_fderiv (by simp)
  obtain ⟨A,B,hA,ha',hB,hb',H⟩ := mem_nhds_prod_iff'.mp (hF.isLittleO.bound ha)
  refine ⟨U ∩ (A ∩ B),ho.inter (hA.inter hB),⟨hU,ha',hb'⟩,R,?_⟩
  intro y hy z hz i t ht he
  apply (hD z hz.1).mpr
  have hh : ‖ρ y - ρ z - fderiv ℝ ρ x (y-z)‖ ≤ a * ‖y-z‖ :=
    H (show (y,z) ∈ A ×ˢ B from ⟨hy.2.2.1,hz.2.2⟩)
  rw [he,norm_smul,Real.norm_of_nonneg ht,R.norm_map,axis_norm,mul_one,
    ← toDual_gradient,toDual_apply_apply,real_inner_smul_right,hR,Real.norm_eq_abs] at hh
  linarith only [(abs_le.mp hh).1,(hD y hy.2.1).mp hy.1]

end NavierStokes.Domain
