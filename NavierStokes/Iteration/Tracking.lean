module

public import NavierStokes.Iteration.Rule
public import NavierStokes.Iteration.Normal

/-!
# The neighbourhood furnished by a uniform single-step theorem

The radius and the tracking time are chosen before the initial state.
The actual PDE premise is local to one slab, at arbitrary derivative order.
-/

@[expose] public section

open Set MeasureTheory Filter
open scoped Topology

noncomputable section

namespace NavierStokes.Iteration.GainRule

variable {d : ℕ} {D : Domain d} {v : D.Path} {K Γ Γ₀ ω₀ : Set (Point d)}
  {L T : ℝ} {p C : ℕ → ℝ} {e : Point d}

/-- The same reference and the same scalar direction are used on all slabs. -/
theorem interior (hr : GainRule v K L p C (scalarEquation D e))
    (hp : ∀ m, 0 < p m) (hK : IsCompact K) (hω : K ⊆ ω₀) (hL : 0 < L) (hT : L ≤ T)
    (hv : D.Free v 0 T) (hc : ContinuousOn v (Ioo 0 L)) :
    ∃ ρ > 0, ∃ b ∈ Ioo 0 L, ∀ x : D.Velocity, x - v 0 ∈ D.V → D.SmallH1 (x - v 0) ρ →
      ∃ (g : SpaceTime d → ℝ) (u : D.Path), InteriorControl ω₀ 0 L g ∧
        D.LerayHopf x (scalarForce e g) u 0 T ∧ ∀ t ∈ Icc b T, u t = v t := by
  obtain ⟨s⟩ := schedule_exists hL hp C
  have hb : s.stop ∈ Ioo 0 L := ⟨s.stop_pos,s.fits⟩
  refine ⟨s.r 0,(s.radius 0).1,s.stop,hb,?_⟩
  intro x hx h₀
  obtain ⟨X,ζ,w,hX,hP,hE,hζ,hD,hB⟩ := s.gain_steps hr hx h₀
  have hs : ContinuousWithinAt v (Icc 0 T) s.stop :=
    (hc.continuousAt (isOpen_Ioo.mem_nhds hb)).continuousWithinAt
  obtain ⟨g,u,hg,hu,he,_⟩ := s.interior (e := e) (w := w) hK hω hT hζ hD hP hE hv hs
    s.error_tendsto (fun j t ht => (hB j t ht).norm_lt.le)
  rw [hX] at hu
  exact ⟨g,u,hg,hu,fun t ht => he t ht.1⟩

/-- Each wall input is scalar, while its velocity belongs to the normal class. -/
theorem normal [NeZero d] (hr : GainRule v K L p C (wallEquation D Γ))
    (hp : ∀ m, 0 < p m) (hK : IsCompact K) (hΓ : K ∩ frontier D.carrier ⊆ Γ₀)
    (hL : 0 < L) (hT : L ≤ T)
    (hv : D.Free v 0 T) (hc : ContinuousOn v (Ioo 0 L)) :
    ∃ ρ > 0, ∃ b ∈ Ioo 0 L, ∀ x : D.Velocity, x - v 0 ∈ D.V → D.SmallH1 (x - v 0) ρ →
      ∃ (g : ℝ → D.Wall ℝ) (u : D.Path), D.SmoothBoundaryControl Γ₀ 0 L g ∧
        D.NormalControlled Γ x g u 0 T ∧ ∀ t ∈ Icc b T, u t = v t := by
  obtain ⟨s⟩ := schedule_exists hL hp C
  have hb : s.stop ∈ Ioo 0 L := ⟨s.stop_pos,s.fits⟩
  refine ⟨s.r 0,(s.radius 0).1,s.stop,hb,?_⟩
  intro x hx h₀
  obtain ⟨X,ζ,w,hX,hP,hE,hζ,hD,hB⟩ := s.gain_steps hr hx h₀
  have hs : ContinuousWithinAt v (Icc 0 T) s.stop :=
    (hc.continuousAt (isOpen_Ioo.mem_nhds hb)).continuousWithinAt
  unfold wallEquation at hP
  choose c hc he using hP
  have hm (j) : ∀ᵐ t ∂timeMeasure (s.time j) (s.time (j+1)), D.SmallH1 (w j t - v t) 2 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    obtain ⟨g,hg,hn⟩ := hB j t (Ioo_subset_Ioc_self ht)
    exact ⟨g,hg,hn.trans_le (mul_le_of_le_one_right (by norm_num) (s.length j).2)⟩
  obtain ⟨g,u,hg,hu,he',_⟩ := s.normal hK hΓ hT hζ hD he hc hE hv hs
    s.error_tendsto (fun j t ht => (hB j t ht).norm_lt.le) hm
  rw [hX] at hu
  exact ⟨g,u,hg,hu,fun t ht => he' t ht.1⟩

end NavierStokes.Iteration.GainRule
