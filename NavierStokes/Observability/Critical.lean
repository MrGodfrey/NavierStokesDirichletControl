module

public import NavierStokes.Observability.Defining
import Mathlib.Topology.DiscreteSubset
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# A defining function with only finitely many interior critical points

For a positive defining function f, critical points of f exp(-⟪w,x⟫)
are a level set of ∇f/f. Sard in equal dimensions and the local inverse
function theorem make the level discrete. Compactness follows from the
nonvanishing derivative at the wall.
-/

@[expose] public section

open Set MeasureTheory Filter InnerProductSpace
open scoped ContDiff RealInnerProductSpace Topology

noncomputable section

namespace NavierStokes.Domain

variable {d : ℕ} {D : Domain d}

private theorem exists_discrete_level {G : Point d → Point d}
    (h : ∀ x ∈ D.carrier, ContDiffAt ℝ ∞ G x) :
    ∃ w, ∀ S ⊆ D.carrier, (∀ x ∈ S, G x = w) → IsDiscrete S := by
  let A := {x ∈ D.carrier | (fderiv ℝ G x).det = 0}
  have hnull : volume (G '' A) = 0 :=
    addHaar_image_eq_zero_of_det_fderivWithin_eq_zero (f' := fderiv ℝ G) volume
      (fun x hx => ((h x hx.1).differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt)
      (fun x hx => hx.2)
  obtain ⟨w,hw⟩ : (G '' A)ᶜ.Nonempty := by
    by_contra hn
    have hu : G '' A = univ := eq_univ_of_forall fun x => by
      by_contra hy
      exact hn ⟨x,hy⟩
    rw [hu] at hnull
    exact (NeZero.ne _) hnull
  refine ⟨w,fun S hS hwS => isDiscrete_iff_forall_mem_exists_isOpen.mpr ?_⟩
  intro x hx
  have hn : (fderiv ℝ G x).toLinearMap.det ≠ 0 :=
    fun he => hw ⟨x,⟨hS hx,he⟩,hwS x hx⟩
  have hj := LinearMap.ker_eq_bot.mp (not_ne_iff.mp (mt LinearMap.det_eq_zero_iff_ker_ne_bot.mpr hn))
  let L := (LinearEquiv.ofInjectiveEndo _ hj).toContinuousLinearEquiv
  have hi : HasStrictFDerivAt G (L : Point d →L[ℝ] Point d) x :=
    (h x (hS hx)).hasStrictFDerivAt_fderiv (by simp)
  let e := hi.toOpenPartialHomeomorph G
  have he : x ∈ e.source := hi.mem_toOpenPartialHomeomorph_source
  refine ⟨e.source,e.open_source,Subset.antisymm (fun y hy => ?_) (singleton_subset_iff.mpr ⟨he,hx⟩)⟩
  exact e.injOn hy.1 he ((hwS y hy.2).trans (hwS x hx).symm)

theorem Defining.critical_subset (F : D.Defining) :
    {x ∈ closure D.carrier | fderiv ℝ F.f x = 0} ⊆ D.carrier := by
  intro x hx
  by_contra hn
  exact F.wall_deriv_ne (D.isOpen.frontier_eq.symm ▸
    (show x ∈ closure D.carrier \ D.carrier from ⟨hx.1,hn⟩)) hx.2

/-- The perturbation can preserve both strict positivity inside and the exact
direction of the differential all along the wall. -/
theorem defining_finite_critical (D : Domain d) :
    ∃ F : D.Defining, {x ∈ closure D.carrier | fderiv ℝ F.f x = 0}.Finite := by
  obtain ⟨F⟩ := D.defining_exists
  let G := fun x => (toDual ℝ (Point d)).symm ((F.f x)⁻¹ • fderiv ℝ F.f x)
  have hG (x) (hx : x ∈ D.carrier) : ContDiffAt ℝ ∞ G x :=
    (toDual ℝ (Point d)).symm.contDiff.contDiffAt.comp x
      ((F.smooth.contDiffAt.inv (F.pos x hx).ne').smul
        (F.smooth.fderiv_right (by simp)).contDiffAt)
  obtain ⟨w,hw⟩ := exists_discrete_level (D := D) hG
  let L := toDual ℝ (Point d) w
  let e := fun x => Real.exp (-(L x))
  have he : ContDiff ℝ ∞ e := L.contDiff.neg.exp
  have hep (x) : 0 < e x := Real.exp_pos _
  have hd (x) : fderiv ℝ (F.f * e) x = e x • (fderiv ℝ F.f x - F.f x • L) := by
    rw [fderiv_mul (F.smooth.differentiable (by simp) x) (he.differentiable (by simp) x)]
    have hde : fderiv ℝ e x = e x • (-L) := by
      unfold e
      rw [fderiv_exp (f := fun y => -L y) L.differentiableAt.neg,fderiv_fun_neg,L.fderiv]
    rw [hde,smul_sub,smul_comm (F.f x),smul_neg,smul_neg,add_comm,sub_eq_add_neg]
  have hwall (x) (hx : x ∈ frontier D.carrier) :
      ∃ c : ℝ, 0 < c ∧ ∀ v, fderiv ℝ (F.f * e) x v = -c * ⟪D.normal x,v⟫ := by
    obtain ⟨c,hc,h⟩ := F.deriv x hx
    refine ⟨e x * c, mul_pos (hep x) hc,fun v => ?_⟩
    rw [hd,F.wall x hx,zero_smul,sub_zero,smul_apply,smul_eq_mul,h,← mul_assoc,mul_neg]
  let R : D.Defining := ⟨F.f * e,F.smooth.mul he,
    fun x hx => mul_pos (F.pos x hx) (hep x),
    fun x hx => mul_eq_zero_of_left (F.wall x hx) _,hwall⟩
  have hK : IsCompact {x ∈ closure D.carrier | fderiv ℝ R.f x = 0} :=
    D.compact_closure.inter_right (isClosed_eq
      (R.smooth.continuous_fderiv (by simp)) continuous_const)
  refine ⟨R,hK.finite (hw _ R.critical_subset ?_)⟩
  intro x hx
  have hz : fderiv ℝ (F.f * e) x = 0 := hx.2
  rw [hd,smul_eq_zero] at hz
  have heq := sub_eq_zero.mp (hz.resolve_left (hep x).ne')
  unfold G
  rw [heq,inv_smul_smul₀ (F.pos x (R.critical_subset hx)).ne']
  exact (toDual ℝ (Point d)).symm_apply_apply w

end NavierStokes.Domain
