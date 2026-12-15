module

public import NavierStokes.Observability.Displacement
public import NavierStokes.Observability.Critical
import Mathlib.Tactic.Linarith

/-!
# Normalized spatial weight for the Carleman argument

The weight has maximum one and all its critical points are in the
arbitrary interior observation region. The outward derivative is strictly
negative along the entire boundary.
-/

@[expose] public section

open Set MeasureTheory Filter InnerProductSpace
open scoped ContDiff RealInnerProductSpace Topology

noncomputable section

namespace NavierStokes.Domain

variable {d : ℕ} {D : Domain d}

variable {ω₀ : Set (Point d)}

/-- The normalized spatial factor η⁰. The lower bound is uniform up to
the boundary, on the complement of the observation region. -/
structure SpatialWeight (D : Domain d) (ω₀ : Set (Point d)) extends D.Defining where
  upper : ∀ x ∈ closure D.carrier, f x ≤ 1
  peak : ∃ x ∈ D.carrier, f x = 1
  lower : ∃ c : ℝ, 0 < c ∧ ∀ x ∈ closure D.carrier \ ω₀, c ≤ ‖gradient f x‖

theorem Defining.nonneg (F : D.Defining) {x : Point d} (h : x ∈ closure D.carrier) :
    0 ≤ F.f x := by
  by_cases hx : x ∈ D.carrier
  · exact (F.pos _ hx).le
  exact (F.wall x (by rw [D.isOpen.frontier_eq]; exact ⟨h,hx⟩)).ge

/-- Pullback by an interior displacement preserves both the boundary jet
and positivity. The critical set pulls back exactly. -/
def Defining.pull (F : D.Defining) (H : Displacement D.carrier) : D.Defining where
  f := F.f ∘ H.φ
  smooth := F.smooth.comp H.smooth
  pos x hx := F.pos _ (H.in_domain hx)
  wall x hx := by
    have h := (H.fixes x ((D.isOpen.frontier_eq ▸ hx : x ∈ closure D.carrier \ D.carrier).2))
    rw [Function.comp_apply,h.self_of_nhds,id_eq,F.wall x hx]
  deriv x hx := by
    have h := H.fixes x ((D.isOpen.frontier_eq ▸ hx : x ∈ closure D.carrier \ D.carrier).2)
    rw [(h.fun_comp F.f).fderiv_eq]
    exact F.deriv x hx

theorem Defining.critical_pull (F : D.Defining) (H : Displacement D.carrier)
    (x : Point d) : fderiv ℝ (F.pull H).f x = 0 ↔ fderiv ℝ F.f (H.φ x) = 0 := by
  change fderiv ℝ (F.f ∘ H.φ) x = 0 ↔ _
  rw [fderiv_comp x (F.smooth.differentiable (by simp) _) (H.smooth.differentiable (by simp) x)]
  constructor
  · intro h
    ext v
    obtain ⟨u,rfl⟩ := H.deriv x v
    exact DFunLike.congr_fun h u
  · intro h
    rw [h]
    exact ContinuousLinearMap.zero_comp _

private theorem no_critical_outside (hω : D.IsInteriorControl ω₀) :
    ∃ F : D.Defining, ∀ x ∈ closure D.carrier \ ω₀, fderiv ℝ F.f x ≠ 0 := by
  obtain ⟨F,hF⟩ := D.defining_finite_critical
  obtain ⟨H,hH⟩ := Displacement.exists_preimage_subset hω hF
  refine ⟨F.pull H,fun x hx he => ?_⟩
  have hi := (F.pull H).critical_subset (a := x) ⟨hx.1,he⟩
  exact hx.2 (hH ⟨⟨subset_closure (H.in_domain hi),(F.critical_pull H x).mp he⟩,hi⟩)

/-- A normalized spatial Carleman weight exists on every domain in the
problem, for any nonempty open observation region. -/
theorem IsInteriorControl.spatialWeight (hω : D.IsInteriorControl ω₀) :
    Nonempty (D.SpatialWeight ω₀) := by
  obtain ⟨F,hF⟩ := no_critical_outside hω
  obtain ⟨x,hx,hm⟩ := D.compact_closure.exists_isMaxOn
    D.connected.nonempty.closure F.smooth.continuous.continuousOn
  have hp : 0 < F.f x := by
    obtain ⟨y,hy⟩ := D.connected.nonempty
    exact (F.pos y hy).trans_le (hm (subset_closure hy))
  have hi : x ∈ D.carrier := by
    by_contra hn
    exact hp.ne' (F.wall x (by rw [D.isOpen.frontier_eq]; exact ⟨hx,hn⟩))
  let a := (F.f x)⁻¹
  have ha : 0 < a := inv_pos.mpr hp
  let f := a • F.f
  have hs : ContDiff ℝ ∞ f := (contDiff_const (c := a)).smul F.smooth
  have hd (y) : fderiv ℝ f y = a • fderiv ℝ F.f y :=
    fderiv_const_smul (F.smooth.differentiable (by simp) y) a
  refine ⟨⟨⟨f,hs,fun y hy => mul_pos ha (F.pos _ hy),?_,?_⟩,?_,⟨x,hi,inv_mul_cancel₀ hp.ne'⟩,?_⟩⟩
  · intro y hy
    exact mul_eq_zero_of_right a (F.wall _ hy)
  · intro y hy
    obtain ⟨c,hc,h⟩ := F.deriv y hy
    refine ⟨a*c,mul_pos ha hc,fun v => ?_⟩
    rw [hd,smul_apply,smul_eq_mul,h,← mul_assoc,mul_neg]
  · intro y hy
    exact (inv_mul_le_iff₀ hp).mpr (by rw [mul_one]; exact hm hy)
  · have he (y) : ‖gradient f y‖ = ‖fderiv ℝ f y‖ :=
      (toDual ℝ (Point d)).symm.norm_map _
    have hk := D.compact_closure.diff hω.2.1
    rcases eq_empty_or_nonempty (closure D.carrier \ ω₀) with hE|hE
    · exact ⟨1,one_pos,fun y hy => (hE ▸ hy : y ∈ (∅ : Set (Point d))).elim⟩
    obtain ⟨z,hz,hmin⟩ :=
      hk.exists_isMinOn hE (hs.continuous_fderiv (by simp)).norm.continuousOn
    have hn : fderiv ℝ f z ≠ 0 := by
      rw [hd]
      exact smul_ne_zero ha.ne' (hF _ hz)
    exact ⟨_,norm_pos_iff.mpr hn,fun y hy => (hmin hy).trans_eq (he y).symm⟩

end NavierStokes.Domain
