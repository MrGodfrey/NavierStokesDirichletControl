module

public import NavierStokes.Equations.PreparedTracking

/-!
# Exact scope of the two remaining tracking problems

The earlier reductions can be reversed by time translation. Thus the
two problems with prepared data are equivalent to the full statements,
including the given continuation of the reference path on a closed tail.
-/

@[expose] public section

open Set

namespace NavierStokes.Targets

variable {d : ℕ} {D : Domain d} {Γ Γ₀ ω : Set (Point d)} {e : Point d}

theorem BoundaryTracking.prepared (S : BoundaryTracking) (hd : d = 2 ∨ d = 3)
    (hΓ : D.IsPatch Γ) (hΓ₀ : D.IsPatch Γ₀) (hs : Γ₀ ⊆ Γ) : D.BoundaryFromV Γ Γ₀ := by
  intro a τ T _ ha hτ x hx v _ hv _
  have hr := hv.shift (-a)
  rw [add_neg_cancel,← sub_eq_add_neg] at hr
  obtain ⟨g,u,hu,hg,ht⟩ := (S d hd D Γ hΓ (τ-a) (T-a)
    (sub_pos.mpr ha) (sub_lt_sub_right hτ a) x _ hr).2 hx.1 Γ₀ hΓ₀ hs
  have hu' := hu.shift a
  have hg' := hg.shift a
  rw [zero_add,sub_add_cancel] at hu' hg'
  refine ⟨_,_,hu',hg',fun t hm => ?_⟩
  have h := ht (t-a) ⟨sub_le_sub_right hm.1 a,sub_le_sub_right hm.2 a⟩
  rwa [sub_neg_eq_add,sub_add_cancel] at h

theorem InteriorTracking.prepared (S : InteriorTracking) (hd : d = 2 ∨ d = 3)
    (he : ‖e‖ = 1) (hω : D.IsInteriorControl ω) : D.InteriorFromV ω e := by
  intro a τ T _ ha hτ x hx v _ hv _
  have hr := hv.shift (-a)
  rw [add_neg_cancel,← sub_eq_add_neg] at hr
  obtain ⟨ζ,u,hζ,hu,ht⟩ := S d hd D e he ω hω (τ-a) (T-a)
    (sub_pos.mpr ha) (sub_lt_sub_right hτ a) x hx.1 _ hr
  have hu' := hu.shift a
  have hζ' := hζ.shift a
  rw [zero_add,sub_add_cancel] at hu' hζ'
  refine ⟨_,_,hζ',hu',fun t hm => ?_⟩
  have h := ht (t-a) ⟨sub_le_sub_right hm.1 a,sub_le_sub_right hm.2 a⟩
  rwa [sub_neg_eq_add,sub_add_cancel] at h

theorem boundaryTracking_iff_prepared :
    BoundaryTracking ↔
      ∀ d, d = 2 ∨ d = 3 → ∀ (D : Domain d) Γ, D.IsPatch Γ →
        ∀ Γ₀, D.IsPatch Γ₀ → Γ₀ ⊆ Γ → D.BoundaryFromV Γ Γ₀ :=
  ⟨fun S _ hd _ _ hΓ _ hΓ₀ hs => S.prepared hd hΓ hΓ₀ hs, boundaryTracking_of_prepared⟩

theorem interiorTracking_iff_prepared :
    InteriorTracking ↔
      ∀ d, d = 2 ∨ d = 3 → ∀ (D : Domain d) (e : Point d), ‖e‖ = 1 →
        ∀ ω, D.IsInteriorControl ω → D.InteriorFromV ω e :=
  ⟨fun S _ hd _ _ he _ hω => S.prepared hd he hω, interiorTracking_of_prepared⟩

end NavierStokes.Targets
