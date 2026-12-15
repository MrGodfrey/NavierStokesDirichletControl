module

public import NavierStokes.Potential.MotionFrame

/-!
# Moving a point between arbitrary interior positions

Concatenate two successive control paths by adding their globally
defined curves and subtracting the common endpoint. All differences
from the stationary curves have disjoint time supports.
-/

@[expose] public section

open Set Filter Topology Metric
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace NavierStokes.Domain

variable {d : ℕ} {D : Domain d} {B : Set (Point d)} {x y z : Point d}

/-- Exact tracking between two points with a freely prescribed time slot. -/
def Reaches (D : Domain d) (B : Set (Point d)) (x y : Point d) : Prop :=
  ∀ a b : ℝ, a < b → ∃ (U : ℝ → Point d → Point d) (γ : ℝ → Point d),
    D.Generated B U ∧ ContDiff ℝ ∞ γ ∧ (∀ t, γ t ∈ D.carrier) ∧
    (∀ t, HasDerivAt γ (U t (γ t)) t) ∧
    (∀ t ≤ a, γ t = x ∧ U t = 0) ∧ (∀ t ≥ b, γ t = y ∧ U t = 0)

theorem Reaches.trans (h : D.Reaches B x y) (k : D.Reaches B y z) :
    D.Reaches B x z := by
  intro a b hab
  obtain ⟨m,ha,hb⟩ := exists_between hab
  obtain ⟨U,γ,hU,hγ,hg,hg',h₁,h₂⟩ := h a m ha
  obtain ⟨V,δ,hV,hδ,hd,hd',h₃,h₄⟩ := k m b hb
  let q := fun t => γ t + δ t - y
  have he (t) (ht : t ≤ m) : q t = γ t := by simp [q,(h₃ t ht).1]
  have he' (t) (ht : m ≤ t) : q t = δ t := by simp [q,(h₂ t ht).1]
  refine ⟨U+V,q,hU.add hV,(hγ.add hδ).sub contDiff_const,?_,?_,?_,?_⟩
  · intro t
    rcases le_total t m with ht|ht
    · rw [he t ht]; exact hg t
    · rw [he' t ht]; exact hd t
  · intro t
    have hdq : HasDerivAt q (U t (γ t) + V t (δ t)) t :=
      ((hg' t).add (hd' t)).sub_const y
    rcases le_total t m with ht|ht
    · rw [(h₃ t ht).2,Pi.zero_apply,add_zero] at hdq
      rw [Pi.add_apply,(h₃ t ht).2,add_zero,he t ht]
      exact hdq
    · rw [(h₂ t ht).2,Pi.zero_apply,zero_add] at hdq
      rw [Pi.add_apply,(h₂ t ht).2,zero_add,he' t ht]
      exact hdq
  · intro t ht
    have hm := ht.trans ha.le
    simp [he t hm,(h₁ t ht).1,(h₁ t ht).2,(h₃ t hm).2]
  · intro t ht
    have hm := hb.le.trans ht
    simp [he' t hm,(h₄ t ht).1,(h₂ t hm).2,(h₄ t ht).2]

theorem smooth_segment (x y : Point d) {a b : ℝ} (hab : a < b) :
    ∃ γ : ℝ → Point d, ContDiff ℝ ∞ γ ∧ (∀ t, γ t ∈ segment ℝ x y) ∧
      (∀ t ≤ a, γ t = x ∧ deriv γ t = 0) ∧ (∀ t ≥ b, γ t = y ∧ deriv γ t = 0) := by
  let θ := fun t => Real.smoothTransition ((t-a)/(b-a))
  have hs : ContDiff ℝ ∞ θ :=
    Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
  let γ := fun t => x + θ t • (y-x)
  have hd (t) : deriv γ t = deriv θ t • (y-x) :=
    (((hs.differentiable (by simp) t).hasDerivAt.smul_const (y-x)).const_add x).deriv
  have h0 (t) : 0 ≤ θ t := Real.smoothTransition.nonneg _
  have h1 (t) : θ t ≤ 1 := Real.smoothTransition.le_one _
  refine ⟨γ,contDiff_const.add (hs.smul contDiff_const),?_,?_,?_⟩
  · intro t
    exact (convex_segment (𝕜 := ℝ) x y).add_smul_sub_mem
      (left_mem_segment _ _ _) (right_mem_segment _ _ _) ⟨h0 t,h1 t⟩
  · intro t ht
    have h : θ t = 0 := Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) (sub_nonneg.mpr hab.le))
    have hm : IsLocalMin θ t := Eventually.of_forall fun u => h.le.trans (h0 u)
    rw [hd,hm.deriv_eq_zero]
    simp [γ,h]
  · intro t ht
    have h : θ t = 1 := Real.smoothTransition.one_of_one_le
      ((one_le_div (sub_pos.mpr hab)).mpr (sub_le_sub_right ht a))
    have hm : IsLocalMax θ t := Eventually.of_forall fun u => (h1 u).trans h.ge
    rw [hd,hm.deriv_eq_zero]
    simp [γ,h]

variable [NeZero d]

theorem reaches_local (hd : 1 < d) (hB : D.IsInteriorControl B) (hx : x ∈ D.carrier) :
    ∃ r : ℝ, 0 < r ∧ ball x r ⊆ D.carrier ∧
      ∀ y ∈ ball x r, ∀ z ∈ ball x r, D.Reaches B y z := by
  obtain ⟨r,hr,hs,h⟩ := exists_tracking_ball hd hB hx
  refine ⟨r,hr,hs,?_⟩
  intro y hy z hz a b hab
  obtain ⟨γ,hγ,hg,h₁,h₂⟩ := smooth_segment y z hab
  have hm (t) := (convex_ball x r).segment_subset hy hz (hg t)
  obtain ⟨U,hU,he,hz⟩ := h γ hγ hm
  exact ⟨U,γ,hU,hγ,fun t => hs (hm t),he,
    fun t ht => ⟨(h₁ t ht).1,hz t (h₁ t ht).2⟩,
    fun t ht => ⟨(h₂ t ht).1,hz t (h₂ t ht).2⟩⟩

theorem reaches_all (hd : 1 < d) (hB : D.IsInteriorControl B)
    (hx : x ∈ D.carrier) (hy : y ∈ D.carrier) : D.Reaches B x y := by
  let U := {z | z ∈ D.carrier ∧ D.Reaches B x z}
  let V := {z | z ∈ D.carrier ∧ ¬ D.Reaches B x z}
  have ho : IsOpen U := by
    apply Metric.isOpen_iff.mpr
    intro z hz
    obtain ⟨r,hr,hs,h⟩ := reaches_local hd hB hz.1
    exact ⟨r,hr,fun w hw => ⟨hs hw,hz.2.trans (h z (mem_ball_self hr) w hw)⟩⟩
  have hp : IsOpen V := by
    apply Metric.isOpen_iff.mpr
    intro z hz
    obtain ⟨r,hr,hs,h⟩ := reaches_local hd hB hz.1
    exact ⟨r,hr,fun w hw => ⟨hs hw,fun he => hz.2 (he.trans (h w hw z (mem_ball_self hr)))⟩⟩
  have hs : D.carrier ⊆ U ∪ V := fun z hz =>
    (Classical.em (D.Reaches B x z)).imp (fun h => ⟨hz,h⟩) (fun h => ⟨hz,h⟩)
  obtain ⟨r,hr,_,h⟩ := reaches_local hd hB hx
  by_contra hn
  obtain ⟨_,_,hu,hv⟩ := D.connected.isPreconnected U V ho hp hs
    ⟨x,hx,hx,h x (mem_ball_self hr) x (mem_ball_self hr)⟩ ⟨y,hy,hy,hn⟩
  exact hv.2 hu.2

end NavierStokes.Domain
