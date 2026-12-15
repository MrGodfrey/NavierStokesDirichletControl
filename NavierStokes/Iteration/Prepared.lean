module

public import NavierStokes.Iteration.Window
public import NavierStokes.Equations.PreparedTracking

/-!
# From approximate entry and a gain window to exact tracking from V

For each reference trajectory, the chosen window only needs to work for
that trajectory. Neither the entry nor the single-step assumption asks
for equality to a reference on a time interval.
-/

@[expose] public section

open Set Filter NavierStokes.Iteration

namespace NavierStokes.Domain

variable {d : ℕ} {D : Domain d} {Γ Γ₀ ω : Set (Point d)} {e : Point d}

theorem interiorFromV_of_window
    (window : ∀ a τ T : ℝ, 0 < a → a < τ → τ < T → ∀ x ∈ D.V, ∀ v : D.Path,
      D.Free v 0 T → D.Free v a T → v a ∈ D.V →
      ∃ b c : ℝ, a < b ∧ b < c ∧ c ≤ τ ∧ ContinuousWithinAt v (Icc 0 T) b ∧
        ContinuousOn v (Ioo b c) ∧ InteriorEntry ω e x v a b ∧
        ∃ (K : Set (Point d)) (p C : ℕ → ℝ), IsCompact K ∧ K ⊆ ω ∧ (∀ m, 0 < p m) ∧
          GainRule (translated v b) K (c-b) p C (scalarEquation D e)) :
    D.InteriorFromV ω e := by
  intro a τ T ha haτ hτ x hx v hv hva hV
  obtain ⟨b,c,hab,hbc,hcτ,hb,hc,hen,K,p,C,hK,hω,hp,hr⟩ :=
    window a τ T ha haτ hτ x hx v hv hva hV
  have ht : b ∈ Icc 0 T := ⟨(ha.trans hab).le,hbc.le.trans (hcτ.trans hτ.le)⟩
  exact hen.track hab.le hbc hcτ hτ.le (hv.restart_strong ht hb) hc hK hω hp hr

theorem boundaryFromV_of_window [NeZero d]
    (window : ∀ a τ T : ℝ, 0 < a → a < τ → τ < T → ∀ x ∈ D.V, ∀ v : D.Path,
      D.Free v 0 T → D.Free v a T → v a ∈ D.V →
      ∃ b c : ℝ, a < b ∧ b < c ∧ c ≤ τ ∧ ContinuousWithinAt v (Icc 0 T) b ∧
        ContinuousOn v (Ioo b c) ∧ NormalEntry Γ Γ₀ x v a b ∧
        ∃ (K : Set (Point d)) (p C : ℕ → ℝ), IsCompact K ∧ K ∩ frontier D.carrier ⊆ Γ₀ ∧
          (∀ m, 0 < p m) ∧ GainRule (translated v b) K (c-b) p C (wallEquation D Γ)) :
    D.BoundaryFromV Γ Γ₀ := by
  intro a τ T ha haτ hτ x hx v hv hva hV
  obtain ⟨b,c,hab,hbc,hcτ,hb,hc,hen,K,p,C,hK,hΓ,hp,hr⟩ :=
    window a τ T ha haτ hτ x hx v hv hva hV
  have ht : b ∈ Icc 0 T := ⟨(ha.trans hab).le,hbc.le.trans (hcτ.trans hτ.le)⟩
  exact hen.track hab.le hbc hcτ hτ.le (hv.restart_strong ht hb) hc hK hΓ hp hr

end NavierStokes.Domain
