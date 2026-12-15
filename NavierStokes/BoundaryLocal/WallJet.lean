module

public import NavierStokes.BoundaryLocal.Wall
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Quantitative smooth wall values independent of the chosen ambient extension -/

@[expose] public section

open Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section

namespace NavierStokes.Linear.Boundary

open Domain Strong

variable {d : ℕ} [NeZero d] {D : Domain d} {Γ : Set (Point d)} (E : D.Enlargement Γ)
    {a h σ : ℝ} {u : E.G.Path} {g : SpaceTime d → Point d}

theorem Wall.derivative (hg : Wall E a h σ u g) (hσ : 0 < σ) (hs : σ ≤ h/12)
    (hu : ∀ k, SmoothOrder E.G k u (Ioo a (a+h))) (l : ℕ)
    {p : SpaceTime d} (hp : p ∈ Icc (a+σ) (a+7*h/8) ×ˢ closure D.carrier) :
    iteratedFDeriv ℝ l g p =
      iteratedFDerivWithin ℝ l (fun z : SpaceTime d => cutoff a h σ z.1 • field u z)
        (Ioo a (a+h) ×ˢ closure E.G.carrier) p := by
  have hd := (uniqueDiffOn_Icc (show a+σ < a+7*h/8 by linarith)).prod D.uniqueDiffOn_closure
  have hd' := (isOpen_Ioo.uniqueDiffOn (𝕜 := ℝ) (s := Ioo a (a+h))).prod E.G.uniqueDiffOn_closure
  have hm := prod_mono (interior_time (a := a) hσ hs) (closure_mono E.sub)
  rw [← iteratedFDerivWithin_eq_iteratedFDeriv hd (hg.smooth.contDiffAt.of_le (by simp)) hp,
    iteratedFDerivWithin_congr hg.values hp]
  apply iteratedFDerivWithin_subset hm hd hd' _ hp
  exact ((((cutoff_smooth a h σ).comp contDiff_fst).contDiffOn).smul
    (field_smooth isOpen_Ioo hu)).of_le (by simp)

theorem Wall.estimate (G : Background d) (hd : d = 2 ∨ d = 3) (p q : ℝ) (l : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ N : ℕ, ∀ {K : Set (Point d)} {a h σ R : ℝ}
        {y : E.G.VGraph} {F : NavierStokes.Force d} {w : ℝ → E.G.VGraph} {e : E.G.Path}
        {g : SpaceTime d → Point d},
      SmoothControl E.G G K a h y σ R F w e → Wall E a h σ (E.G.massInclusion ∘ w) g →
      p ≤ a → a+h ≤ q → 0 < σ → σ ≤ 1 → σ ≤ h/12 →
      ∀ t, ∀ x ∈ closure D.carrier, ‖iteratedFDeriv ℝ l g (t,x)‖ ≤ C * σ⁻¹^N * R := by
  obtain ⟨C,hC,N,hc⟩ := SmoothControl.product_estimate E.G G hd p q l
  refine ⟨C,hC,N,?_⟩
  intro K a h σ R y F w e g H hg hp hq hσ hs hh t x hx
  by_cases ht : t ∈ Icc (a+σ) (a+7*h/8)
  · rw [hg.derivative E hσ hh (H.orders hd) _ ⟨ht,hx⟩]
    exact hc H hp hq hσ hs hh t (interior_time hσ hh ht) ht.1 x (closure_mono E.sub hx)
  have hn : (t,x) ∉ tsupport g := fun hm => ht (hg.support hm).1
  rw [image_eq_zero_of_notMem_tsupport (fun hm => hn (tsupport_iteratedFDeriv_subset _ hm)),
    norm_zero]
  have hr := (norm_nonneg _).trans (H.form a (left_mem_Icc.mpr (by linarith)))
  have := zero_le_one.trans hC
  positivity

end NavierStokes.Linear.Boundary
