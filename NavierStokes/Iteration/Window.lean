module

public import NavierStokes.Iteration.Tracking
public import NavierStokes.Equations.InteriorDensity

/-!
# Entering the tracking neighbourhood on a translated time window

The entry assumptions are approximate. They concern only the time before
the gain rule is applied. The smooth scalar controls are joined without
changing the given direction or enlarging the active spatial region.
-/

@[expose] public section

open Set MeasureTheory Filter
open scoped Topology

noncomputable section

namespace NavierStokes.Iteration

variable {d : ℕ} {D : Domain d} {v : D.Path} {x : D.Velocity}
  {K Γ Γ₀ ω₀ : Set (Point d)} {e : Point d} {a b c τ T : ℝ} {p C : ℕ → ℝ}

def InteriorEntry (ω₀ : Set (Point d)) (e : Point d) (x : D.Velocity) (v : D.Path)
    (a b : ℝ) : Prop :=
  ∀ ε > 0, ∃ (ζ : SpaceTime d → ℝ) (w : D.Path),
    InteriorControl ω₀ a b ζ ∧ D.LerayHopf x (scalarForce e ζ) w a b ∧
    w b - v b ∈ D.V ∧ D.SmallH1 (w b - v b) ε

def NormalEntry (Γ Γ₀ : Set (Point d)) (x : D.Velocity) (v : D.Path) (a b : ℝ) : Prop :=
  ∀ ε > 0, ∃ (g : ℝ → D.Wall ℝ) (w : D.Path),
    D.SmoothBoundaryControl Γ₀ a b g ∧ D.NormalControlled Γ x g w a b ∧
    w b - v b ∈ D.V ∧ D.SmallH1 (w b - v b) ε

/-- The step rule is stated using the local clock on the chosen window. -/
def translated (v : D.Path) (b : ℝ) : D.Path := fun t => v (t+b)

theorem translated_free (hv : D.Free v b T) : D.Free (translated v b) 0 (T-b) := by
  unfold translated
  simpa only [sub_neg_eq_add,add_neg_cancel,← sub_eq_add_neg] using hv.shift (-b)

theorem translated_continuous (hv : ContinuousOn v (Ioo b c)) :
    ContinuousOn (translated v b) (Ioo 0 (c-b)) := by
  refine hv.comp (continuous_id.add continuous_const).continuousOn ?_
  intro t ht
  change t + b ∈ Ioo b c
  exact ⟨lt_add_of_pos_left _ ht.1,(lt_sub_iff_add_lt).mp ht.2⟩

theorem InteriorEntry.track (hen : InteriorEntry ω₀ e x v a b)
    (hab : a ≤ b) (hbc : b < c) (hcτ : c ≤ τ) (hτ : τ ≤ T)
    (hv : D.Free v b T) (hc : ContinuousOn v (Ioo b c))
    (hK : IsCompact K) (hω : K ⊆ ω₀) (hp : ∀ m, 0 < p m)
    (hr : GainRule (translated v b) K (c-b) p C (scalarEquation D e)) :
    ∃ (ζ : SpaceTime d → ℝ) (u : D.Path), InteriorControl ω₀ a τ ζ ∧
      D.LerayHopf x (scalarForce e ζ) u a T ∧ ∀ t ∈ Icc τ T, u t = v t := by
  obtain ⟨ρ,hρ,r,hr',H⟩ := hr.interior hp hK hω (sub_pos.mpr hbc)
    (sub_le_sub_right (hcτ.trans hτ) b) (translated_free hv) (translated_continuous hc)
  obtain ⟨ζ,w,hζ,hw,hV,hmin⟩ := hen ρ hρ
  have h0 : translated v b 0 = v b := by simp [translated]
  rw [h0] at H
  obtain ⟨η,u,hη,hu,htail⟩ := H (w b) hV hmin
  have hη' : InteriorControl ω₀ b τ (shiftField b η) := by
    apply InteriorControl.enlarge _ le_rfl hcτ
    simpa only [zero_add,sub_add_cancel] using hη.shift b
  have hu' : D.LerayHopf (w b) (scalarForce e (shiftField b η)) (fun t => u (t-b)) b T := by
    simpa only [zero_add,sub_add_cancel,shiftField_scalarForce] using hu.shift b
  have hsum := hζ.join hη' hab (hbc.le.trans hcτ)
  refine ⟨_,_,hsum,(hw.add_later_control hη').join (hu'.add_earlier_control hζ) hab
    ((hbc.le.trans hcτ).trans hτ) hu'.initial.symm (hsum.1.continuous.smul continuous_const),?_⟩
  intro t ht
  rw [joinPath_right (hbc.trans_le (hcτ.trans ht.1))]
  have he := htail (t-b) ⟨hr'.2.le.trans (sub_le_sub_right (hcτ.trans ht.1) _),
    sub_le_sub_right ht.2 _⟩
  simpa only [translated,sub_add_cancel] using he

theorem NormalEntry.track [NeZero d] (hen : NormalEntry Γ Γ₀ x v a b)
    (hab : a ≤ b) (hbc : b < c) (hcτ : c ≤ τ) (hτ : τ ≤ T)
    (hv : D.Free v b T) (hc : ContinuousOn v (Ioo b c))
    (hK : IsCompact K) (hΓ : K ∩ frontier D.carrier ⊆ Γ₀) (hp : ∀ m, 0 < p m)
    (hr : GainRule (translated v b) K (c-b) p C (wallEquation D Γ)) :
    ∃ (g : ℝ → D.Wall ℝ) (u : D.Path), D.NormalControlled Γ x g u a T ∧
      D.SmoothBoundaryControl Γ₀ a τ g ∧ ∀ t ∈ Icc τ T, u t = v t := by
  obtain ⟨ρ,hρ,r,hr',H⟩ := hr.normal hp hK hΓ (sub_pos.mpr hbc)
    (sub_le_sub_right (hcτ.trans hτ) b) (translated_free hv) (translated_continuous hc)
  obtain ⟨g,w,hg,hw,hV,hmin⟩ := hen ρ hρ
  have h0 : translated v b 0 = v b := by simp [translated]
  rw [h0] at H
  obtain ⟨h,u,hh,hu,htail⟩ := H (w b) hV hmin
  have hh' : D.SmoothBoundaryControl Γ₀ b τ (fun t => h (t-b)) := by
    have h' := hh.shift b
    rw [zero_add,sub_add_cancel] at h'
    obtain ⟨f,hf,hc',hs,he⟩ := h'
    exact ⟨f,hf,hc',hs.trans (prod_mono (Ioo_subset_Ioo le_rfl hcτ) Subset.rfl),he⟩
  have hu' := hu.shift b
  rw [zero_add,sub_add_cancel] at hu'
  refine ⟨_,_,hw.join hu' hab ((hbc.le.trans hcτ).trans hτ) hu'.initial.symm,
    hg.join hh' hab (hbc.le.trans hcτ),?_⟩
  intro t ht
  rw [joinPath_right (hbc.trans_le (hcτ.trans ht.1))]
  have he := htail (t-b) ⟨hr'.2.le.trans (sub_le_sub_right (hcτ.trans ht.1) _),
    sub_le_sub_right ht.2 _⟩
  simpa only [translated,sub_add_cancel] using he

end NavierStokes.Iteration
