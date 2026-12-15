module

public import NavierStokes.BoundaryEntry.Entry
public import NavierStokes.Iteration.Regular
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel

/-! # From smooth vector-to-normal transfer to the translated entry rule -/

@[expose] public section

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section

namespace NavierStokes.Linear.Boundary.Entry

open Domain Iteration

variable {d : ℕ} {D : Domain d} {Γ Γ₀ Γ₁ : Set (Point d)}
    {a b : ℝ} {x : D.Velocity} {v : D.Path}

/-- Converting a smooth vector arc into a scalar normal control only
requires a short window. Its error is measured in the zero-trace graph. -/
def Transfer (D : Domain d) (Γ Γ₀ Γ₁ : Set (Point d)) : Prop :=
  ∀ {a b : ℝ} {Y : Pair d} {x : D.Velocity}, SmoothArc D Γ₁ a b Y →
    b-a ≤ 1 → ⇑x =ᵐ[D.bulk] Y.U a → ∀ η : ℝ, 0 < η →
    ∃ c : ℝ → D.Wall ℝ, ∃ u : D.Path,
      D.SmoothBoundaryControl Γ₀ a b c ∧ D.NormalControlled Γ x c u a b ∧
      ∃ z : D.VGraph, ‖z‖ < η ∧ ⇑(u b - D.VEmbed z) =ᵐ[D.bulk] Y.U b

def MarginTransfer (D : Domain d) (Γ Γ₀ Γ₁ : Set (Point d)) : Prop :=
  ∀ {a b : ℝ} {Y : Pair d} {x : D.Velocity}, SmoothArc D Γ₁ a b Y → Margin D a b Y →
    b-a ≤ 1 → ⇑x =ᵐ[D.bulk] Y.U a → ∀ η : ℝ, 0 < η →
    ∃ c : ℝ → D.Wall ℝ, ∃ u : D.Path,
      D.SmoothBoundaryControl Γ₀ a b c ∧ D.NormalControlled Γ x c u a b ∧
      ∃ z : D.VGraph, ‖z‖ < η ∧ ⇑(u b - D.VEmbed z) =ᵐ[D.bulk] Y.U b

theorem MarginTransfer.normal_entry (h : MarginTransfer D Γ Γ₀ Γ₁)
    (hd : d = 2 ∨ d = 3) (hlayers : ∀ G : Domain d, G.BuildsLayers)
    (hΓ : D.IsPatch Γ₁) (hab : a < b) (hx : x ∈ D.H) (hv : v b ∈ D.V) :
    NormalEntry Γ Γ₀ x v a b := by
  have : NeZero d := ⟨by rcases hd with rfl | rfl <;> decide⟩
  intro ε hε
  obtain ⟨w,hw⟩ := D.exists_lerayHopf hd hab hx continuous_zero
  obtain ⟨s,hs,hws⟩ := exists_time hw.dirichlet (le_max_left a (b-1))
    (max_lt hab (by linarith)) le_rfl
  have has := (le_max_left ..).trans_lt hs.1
  obtain ⟨y,hy⟩ := D.range_VEmbed.symm ▸ hv
  obtain ⟨z,hz⟩ := D.range_VEmbed.symm ▸ hws
  obtain ⟨E⟩ := hΓ.enlarge
  obtain ⟨j,hj,u,Y,hu,hY,hm,hj',z₁,h₁,hz₁⟩ :=
    smooth_entry_margin_on E hd (hlayers E.G) hs.2 z y (half_pos hε)
  obtain ⟨c,U,hc,hU,z₂,h₂,hz₂⟩ := h hY hm
    (by linarith only [hj.1,(le_max_right ..).trans_lt hs.1]) hj' _ (half_pos hε)
  rw [hz] at hu
  have H := (hw.shorten hs.2.le).join hu has.le hj.1.le hu.initial.symm continuous_zero
  have haj := has.trans hj.1
  have he : joinPath s w u j = U j := by rw [joinPath_right hj.1,hU.initial]
  refine ⟨_,_,hc.prepend_zero haj.le,
    (H.asNormal Γ haj).join hU haj.le hj.2.le he,?_⟩
  rw [joinPath_right hj.2]
  have heq : U b - v b = D.VEmbed (z₁+z₂) := by
    have he' : U b - D.VEmbed z₂ = D.VEmbed (y+z₁) := Lp.ext (hz₂.trans hz₁.symm)
    rw [sub_eq_iff_eq_add.mp he',map_add,hy,map_add]
    abel
  rw [heq]
  refine ⟨D.VEmbed_mem _,(D.smallH1_iff_VNorm (D.VEmbed_mem _)).mpr ?_⟩
  rw [D.VNorm_embed]
  exact (norm_add_le _ _).trans_lt (by linarith)

theorem Transfer.normal_entry (h : Transfer D Γ Γ₀ Γ₁)
    (hd : d = 2 ∨ d = 3) (hlayers : ∀ G : Domain d, G.BuildsLayers)
    (hΓ : D.IsPatch Γ₁) (hab : a < b) (hx : x ∈ D.H) (hv : v b ∈ D.V) :
    NormalEntry Γ Γ₀ x v a b := by
  have hm : MarginTransfer D Γ Γ₀ Γ₁ := fun hY _ => h hY
  exact hm.normal_entry hd hlayers hΓ hab hx hv

theorem Transfer.prepared (h : Transfer D Γ Γ₀ Γ₁)
    (hd : d = 2 ∨ d = 3) (hlayers : ∀ G : Domain d, G.BuildsLayers)
    (hΓ : D.IsPatch Γ₁) (gain : D.NormalGain Γ Γ₀) : D.BoundaryFromV Γ Γ₀ := by
  refine gain.prepared hd ?_
  intro a b c T _ hab hbc _ x hx v _ _ hw
  exact h.normal_entry hd hlayers hΓ hab (D.closure_V_subset_H (subset_closure hx))
    (hw.values _ (left_mem_Icc.mpr hbc.le))

end NavierStokes.Linear.Boundary.Entry
