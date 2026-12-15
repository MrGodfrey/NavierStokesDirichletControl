module

public import NavierStokes.Equations.EnlargeMomentum
public import NavierStokes.Equations.Targets

/-! # A force outside the old domain induces an admissible vector wall control -/

@[expose] public section

open Set Filter MeasureTheory
open scoped RealInnerProductSpace ContDiff

noncomputable section

namespace NavierStokes.Domain.Enlargement

variable {d : ℕ} {D : Domain d} {Γ : Set (Point d)} (h : D.Enlargement Γ)
variable {a b : ℝ} {u : h.G.Path} {f : Force d}

theorem restrict_weak (hu : h.G.WeakOn u a b) : D.WeakOn (h.restrict ∘ u) a b := by
  intro y
  simpa only [h.inner_extend,Function.comp_apply] using hu (h.extend y)

def restrictDerivs {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    h.G.Derivs E →L[ℝ] D.Derivs E :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => D.Bulk E)).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.pi fun i =>
      h.restrict ∘L PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin d => h.G.Bulk E) i

variable [NeZero d]

theorem restrict_timeH1 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {v : ℝ → h.G.Bulk E} {g : ℝ → h.G.Derivs E} (hv : h.G.TimeH1 v g a b) :
    D.TimeH1 (h.restrict ∘ v) (h.restrictDerivs ∘ g) a b := by
  have h₁ := (h.restrict (E := E)).comp_memLp' hv.1
  have h₂ := (h.restrictDerivs (E := E)).comp_memLp' hv.2.1
  refine ⟨h₁,h₂,?_⟩
  filter_upwards [hv.2.2] with t ht
  exact h.restrict_grad (z := WithLp.toLp 2 (v t,g t)) ht

theorem restrict_leray_patch {x : h.G.Velocity} (hu : h.G.LerayHopf x f u a b)
    (hf : EqOn f 0 (D.cylinder a b)) :
    D.WeakControlled h.patch (h.restrict x) (h.restrict ∘ u) a b where
  initial := by rw [Function.comp_apply,hu.initial]
  strong_initial := h.restrict.continuous.continuousAt.comp_continuousWithinAt hu.strong_initial
  weak := h.restrict_weak hu.weak
  values := fun t ht => h.restrict_H (hu.values t ht)
  spatial := by
    obtain ⟨g,hg,_⟩ := hu.energy
    exact ⟨_,h.restrict_timeH1 hg⟩
  admissible := hu.dirichlet.mono fun _ ht => h.restrict_V ht
  momentum := by
    obtain ⟨p,hp⟩ := hu.momentum
    exact ⟨_,h.restrict_momentum hp hf⟩

theorem restrict_leray {x : h.G.Velocity} (hu : h.G.LerayHopf x f u a b)
    (hf : EqOn f 0 (D.cylinder a b)) :
    D.WeakControlled Γ (h.restrict x) (h.restrict ∘ u) a b :=
  { h.restrict_leray_patch hu hf with
    values := fun t ht => h.restrict_HGamma (hu.values t ht)
    admissible := hu.dirichlet.mono fun _ ht => h.restrict_VGamma ht }

theorem restrict_leray_extend {x : D.Velocity} (hu : h.G.LerayHopf (h.extend x) f u a b)
    (hf : EqOn f 0 (D.cylinder a b)) :
    D.WeakControlled Γ x (h.restrict ∘ u) a b := by
  simpa only [h.restrict_extend] using h.restrict_leray hu hf

theorem transfer_interior {ω₀ : Set (Point d)} (hω₀ : ω₀ ⊆ h.G.carrier \ closure D.carrier)
    {e : Point d} {x y : D.Velocity} {T η : ℝ}
    (ha : h.G.InteriorApproximation ω₀ e (h.extend x) (h.extend y) T η) :
    ∃ v : D.Path, D.WeakControlled Γ x v 0 T ∧ ‖v T - y‖ < η ∧
      (y ∈ D.V → D.SmallH1 (v T - y) η) := by
  obtain ⟨ζ,u,hζ,hu,hn,hv⟩ := ha
  have hf : EqOn (scalarForce e ζ) 0 (D.cylinder 0 T) := by
    intro z hz
    have he : ζ z = 0 := image_eq_zero_of_notMem_tsupport fun h =>
      (hω₀ (hζ.2.2 h).2).2 (subset_closure hz.2)
    simp [scalarForce,he]
  refine ⟨_,h.restrict_leray_extend hu hf,?_,?_⟩
  · have hle := (h.restrict_norm (u T - h.extend y)).trans_lt hn
    simpa only [map_sub,h.restrict_extend,Function.comp_apply] using hle
  intro hy
  simpa only [map_sub,h.restrict_extend,Function.comp_apply] using
    h.restrict_smallH1 (hv (h.extend_V hy))

end NavierStokes.Domain.Enlargement
