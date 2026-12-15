module

public import NavierStokes.Iteration.Prepared
public import NavierStokes.Strong.RegularWindow
public import NavierStokes.Equations.TrackingEquivalence

/-!
# Steering to a regular reference window

The approximate entry and the one-step estimates can be proved
independently. No time regularity or restart assumption is required of
the original reference beyond the definition of a free trajectory.
-/

@[expose] public section

open Set Filter NavierStokes.Iteration NavierStokes.Strong
namespace NavierStokes.Domain

variable {d : ℕ} {D : Domain d} {Γ Γ₀ ω : Set (Point d)} {e : Point d}

def ScalarGain (D : Domain d) (ω : Set (Point d)) (e : Point d) : Prop :=
  ∀ b c T : ℝ, 0 < b → b < c → c < T → ∀ v : D.Path, RegularWindow D v b c T →
    ∃ (K : Set (Point d)) (p C : ℕ → ℝ), IsCompact K ∧ K ⊆ ω ∧ (∀ m, 0 < p m) ∧
      GainRule (translated v b) K (c-b) p C (scalarEquation D e)

def NormalGain (D : Domain d) (Γ Γ₀ : Set (Point d)) : Prop :=
  ∀ b c T : ℝ, 0 < b → b < c → c < T → ∀ v : D.Path, RegularWindow D v b c T →
    ∃ (K : Set (Point d)) (p C : ℕ → ℝ), IsCompact K ∧ K ∩ frontier D.carrier ⊆ Γ₀ ∧
      (∀ m, 0 < p m) ∧ GainRule (translated v b) K (c-b) p C (wallEquation D Γ)

theorem ScalarGain.prepared (gain : D.ScalarGain ω e) (hd : d = 2 ∨ d = 3)
    (enter : ∀ a b c T : ℝ, 0 < a → a < b → b < c → c < T → ∀ x ∈ D.V, ∀ v : D.Path,
      D.Free v a T → v a ∈ D.V → RegularWindow D v b c T → InteriorEntry ω e x v a b) :
    D.InteriorFromV ω e := by
  intro a τ T ha haτ hτ x hx v _ hva hV
  obtain ⟨b,c,hab,hbc,hcτ,hw⟩ := regular_window hd hva le_rfl haτ hτ.le
  obtain ⟨K,p,C,hK,hω,hp,hr⟩ := gain b c T (ha.trans hab) hbc (hcτ.trans hτ) v hw
  have hen := enter a b c T ha hab hbc (hcτ.trans hτ) x hx v hva hV hw
  exact hen.track hab.le hbc hcτ.le hτ.le hw.restart (hw.time.continuousOn.mono
    Ioo_subset_Icc_self) hK hω hp hr

theorem NormalGain.prepared (gain : D.NormalGain Γ Γ₀) (hd : d = 2 ∨ d = 3)
    (enter : ∀ a b c T : ℝ, 0 < a → a < b → b < c → c < T → ∀ x ∈ D.V, ∀ v : D.Path,
      D.Free v a T → v a ∈ D.V → RegularWindow D v b c T → NormalEntry Γ Γ₀ x v a b) :
    D.BoundaryFromV Γ Γ₀ := by
  have : NeZero d := ⟨by rcases hd with rfl | rfl <;> decide⟩
  intro a τ T ha haτ hτ x hx v _ hva hV
  obtain ⟨b,c,hab,hbc,hcτ,hw⟩ := regular_window hd hva le_rfl haτ hτ.le
  obtain ⟨K,p,C,hK,hΓ,hp,hr⟩ := gain b c T (ha.trans hab) hbc (hcτ.trans hτ) v hw
  have hen := enter a b c T ha hab hbc (hcτ.trans hτ) x hx v hva hV hw
  exact hen.track hab.le hbc hcτ.le hτ.le hw.restart (hw.time.continuousOn.mono
    Ioo_subset_Icc_self) hK hΓ hp hr

end NavierStokes.Domain
