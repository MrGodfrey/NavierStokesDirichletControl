module

public import NavierStokes.Potential.WallMotion
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Abel

/-!
# Small compactly supported deformations of the identity

On a common compact set the Jacobians approach the identity uniformly.
The quantitative inverse theorem on the entire space gives a global
homeomorphism. Its inverse is smooth by the local inverse theorem.
-/

@[expose] public section

open Set Filter
open scoped ContDiff Topology NNReal

namespace NavierStokes.Domain.WallMotion

variable {d : ℕ} {D : Domain d}

private theorem homeomorph_of_close {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : E → E} (hf : Differentiable ℝ f)
    (h : ∀ x, ‖fderiv ℝ f x - ContinuousLinearMap.id ℝ E‖ < 1/2) :
    ∃ e : E ≃ₜ E, ⇑e = f := by
  let L := ContinuousLinearEquiv.refl ℝ E
  have hd (x : E) : ‖fderiv ℝ (f - id) x‖ ≤ 1/2 := by
    rw [((hf x).hasFDerivAt.sub (hasFDerivAt_id x)).fderiv]
    exact (h x).le
  have ha : ApproximatesLinearOn f (L : E →L[ℝ] E) univ (1/2) := by
    intro x hx y hy
    have he := (convex_univ (𝕜 := ℝ) (E := E)).norm_image_sub_le_of_norm_fderiv_le
      (fun x _ => (hf x).sub (differentiableAt_id)) (fun x _ => hd x) hy hx
    change ‖f x - f y - (x - y)‖ ≤ _
    rw [show f x - f y - (x - y) = f x - x - (f y - y) by abel]
    simpa only [Pi.sub_apply, id_eq, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat] using he
  have hsmall : Subsingleton E ∨ (1/2 : ℝ≥0) < ‖(L.symm : E →L[ℝ] E)‖₊⁻¹ := by
    rcases subsingleton_or_nontrivial E with hE | hE
    · exact Or.inl hE
    · right
      change (1/2 : ℝ≥0) < ‖ContinuousLinearMap.id ℝ E‖₊⁻¹
      rw [ContinuousLinearMap.nnNorm_id]
      norm_num
  exact ⟨ha.toHomeomorph f hsmall, rfl⟩

private theorem smooth_inverse (e : Point d ≃ₜ Point d) (hs : ContDiff ℝ ∞ e)
    (hi : ∀ x, (fderiv ℝ e x).IsInvertible) :
    ContDiff ℝ ∞ (Function.invFun e) := by
  have he : Function.invFun e = e.symm := by
    funext y
    exact e.injective ((Function.rightInverse_invFun e.surjective y).trans (e.apply_symm_apply y).symm)
  rw [he]
  apply contDiff_iff_contDiffAt.mpr
  intro y
  obtain ⟨A, hA⟩ := hi (e.symm y)
  have h : HasFDerivAt e (A : Point d →L[ℝ] Point d) (e.symm y) := by
    rw [hA]
    exact (hs.differentiable (by simp) _).hasFDerivAt
  exact e.toOpenPartialHomeomorph.contDiffAt_symm (a := y) (mem_univ y) h hs.contDiffAt

private theorem diffeo_of_close {f : Point d → Point d} (hs : ContDiff ℝ ∞ f)
    (h : ∀ x, ‖fderiv ℝ f x - ContinuousLinearMap.id ℝ _‖ < 1/2)
    (hi : ∀ x, (fderiv ℝ f x).IsInvertible) :
    Function.Bijective f ∧ ContDiff ℝ ∞ (Function.invFun f) := by
  obtain ⟨e, rfl⟩ := homeomorph_of_close (hs.differentiable (by simp)) h
  exact ⟨e.bijective, smooth_inverse e hs hi⟩

private def goodJacobian (A : Point d →L[ℝ] Point d) : Prop :=
  ‖A - ContinuousLinearMap.id ℝ _‖ < 1/2 ∧ A.IsInvertible ∧ 0 < A.det

private theorem eventually_good :
    ∀ᶠ A in 𝓝 (ContinuousLinearMap.id ℝ (Point d)), goodJacobian A := by
  let I := ContinuousLinearMap.id ℝ (Point d)
  have hi : I.IsInvertible := ⟨ContinuousLinearEquiv.refl ℝ _, rfl⟩
  have hd : 0 < I.det := by
    change (0:ℝ) < LinearMap.det (LinearMap.id : Point d →ₗ[ℝ] Point d)
    rw [LinearMap.det_id]
    exact zero_lt_one
  have hc : Continuous (fun A : Point d →L[ℝ] Point d => ‖A - I‖) :=
    (continuous_id.sub continuous_const).norm
  have h₀ : ‖I - I‖ < 1/2 := by norm_num
  exact ((hc.tendsto I).eventually (gt_mem_nhds h₀)).and
    (hi.eventually_nhds.and ((ContinuousLinearMap.continuous_det.tendsto I).eventually
      (lt_mem_nhds hd)))

theorem smooth_jacobian {φ : Point d → Point d → Point d}
    (hs : ContDiff ℝ ∞ φ.uncurry) :
    ContDiff ℝ ∞ (fun z : Point d × Point d => fderiv ℝ (φ z.1) z.2) := by
  have hc : ContDiff ℝ ∞ (fun z : (Point d × Point d) × Point d => φ z.1.1 z.2) :=
    hs.comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)
  exact hc.fderiv (f := fun z : Point d × Point d => φ z.1) contDiff_snd (by simp)

private theorem uniform_good {φ : Point d → Point d → Point d}
    (hs : ContDiff ℝ ∞ φ.uncurry) (hz : ∀ y, φ 0 y = y)
    {K : Set (Point d)} (hk : IsCompact K) (hoff : ∀ p, ∀ y ∉ K, φ p y = y) :
    ∀ᶠ p in 𝓝 (0 : Point d), ∀ y, goodJacobian (fderiv ℝ (φ p) y) := by
  have h : ∀ᶠ p in 𝓝 (0 : Point d), ∀ y ∈ K, goodJacobian (fderiv ℝ (φ p) y) := by
    apply hk.eventually_forall_of_forall_eventually
    intro y _
    have ht := (smooth_jacobian hs).continuous.tendsto (0, y)
    have hid : φ 0 = id := funext hz
    simp only [hid, fderiv_id] at ht
    exact ht.eventually eventually_good
  filter_upwards [h] with p hp y
  by_cases hy : y ∈ K
  · exact hp y hy
  · have hid : φ p =ᶠ[𝓝 y] id := by
      filter_upwards [hk.isClosed.isOpen_compl.mem_nhds hy] with z hz
      exact hoff p z hz
    rw [hid.fderiv_eq, fderiv_id]
    exact eventually_good.self_of_nhds

/-- Compact support controls all spatial derivatives needed for the
global inverse theorem. Domain membership is checked in both directions. -/
theorem of_compact_support {φ : Point d → Point d → Point d}
    (hs : ContDiff ℝ ∞ φ.uncurry) (hz : ∀ y, φ 0 y = y)
    {K : Set (Point d)} (hk : IsCompact K) (hoff : ∀ p, ∀ y ∉ K, φ p y = y)
    (hin : ∀ p y, φ p y ∈ D.carrier ↔ y ∈ D.carrier) :
    ∃ M : D.WallMotion, M.phi = φ := by
  suffices h : ∀ᶠ p in 𝓝 (0 : Point d), Function.Bijective (φ p) ∧
      ContDiff ℝ ∞ (Function.invFun (φ p)) ∧ (∀ y, 0 < (fderiv ℝ (φ p) y).det) ∧
      BijOn (φ p) D.carrier D.carrier from ⟨⟨φ, hs, hz, h⟩, rfl⟩
  filter_upwards [uniform_good hs hz hk hoff] with p hp
  have hs' : ContDiff ℝ ∞ (φ p) := hs.comp (contDiff_const.prodMk contDiff_id)
  obtain ⟨hb, hc⟩ := diffeo_of_close hs' (fun y => (hp y).1) (fun y => (hp y).2.1)
  refine ⟨hb, hc, fun y => (hp y).2.2, (fun y hy => (hin p y).mpr hy),
    hb.injective.injOn, ?_⟩
  intro y hy
  obtain ⟨z, rfl⟩ := hb.surjective y
  exact ⟨z, (hin p z).mp hy, rfl⟩

end NavierStokes.Domain.WallMotion
