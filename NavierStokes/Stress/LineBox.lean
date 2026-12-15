module

public import NavierStokes.Stress.LineCutoff
import Mathlib.Tactic.Ring

@[expose] public section

namespace NavierStokes.Stress.Line

noncomputable section

open Set Smooth Filter Topology
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A two-wave correction with no error term and no frequency parameter. -/
structure Correction (A : Axes E (Fin 2)) (K : Set E) (g u v p : Smooth E) : Prop where
  first : Supported K u
  second : Supported K v
  pressure : Supported K p
  balance : g + meanForce A.d (potential A.d 0 u) 1 + meanForce A.d (potential A.d 0 v) 1 +
    A.d 1 p = 0

theorem two_wave [FiniteDimensional ℝ E] (s : BoxSystem E (Fin 2))
    {U : Set E} (hc : IsCompact s.K) (ho : IsOpen U) (hs : s.K ⊆ U)
    {g : Smooth E} (hg : Supported s.K g) (hm : s.raw [1,0] g = 0) :
    ∃ K, IsCompact K ∧ s.K ⊆ K ∧ K ⊆ U ∧ ∃ u v p, Correction s.a K g u v p := by
  obtain ⟨l,r,hl,hu,hr,hg'⟩ := factor s hg hm
  obtain ⟨V,hV,hv,hw⟩ := profile_partner s
  obtain ⟨K,k,hK,hsK,hKU,hk,he,ht⟩ := transverse_cutoff s hc ho hs hl hu
  have h₀ : s.a.d 0 (s.position 0) = 1 := by simpa [Axes.d] using s.position_derivative 0 0
  have h₁ : s.a.d 1 (s.position 0) = 0 := by simpa [Axes.d] using s.position_derivative 0 1
  have hm' : Supported (slab s) (s.position 1 * profile s) :=
    (tsupport_mul_subset_right (f := (s.position 1).val) (g := (profile s).val)).trans
      (profile_support s)
  obtain ⟨u,v,b,h₁',h₂',hb,ha⟩ := combine s.a h₀ h₁ hl.derivative hk.derivative he
    (profile_flat s).derivative hv hw (Set.Subset.trans hu hsK) (ht _ (profile_support s))
    (Set.Subset.trans (flat_mul s hl hu hV) hsK) (ht _ hV)
    (Set.Subset.trans (flat_mul s hl hu hm') hsK)
  exact ⟨K,hK,hsK,hKU,u,v,pressure s.a u v b r,h₁',h₂',
    pressure_support s.a h₁' h₂' hb (Set.Subset.trans hr hsK),cancel s.a hg' ha⟩

open BoxVolume

variable {a b : Fin 2 → ℝ} {I : Set ℝ} {G : Set (Space 2)}

theorem compact_cancellation (hab : ∀ i, a i < b i) (hI : IsOpen I) (hQ : region a b ⊆ G)
    {g : Smooth (SpaceTime 2)} (hc : HasCompactSupport g.val)
    (hg : Supported (I ×ˢ region a b) g) (hm : ∀ t ∈ I, (∫ y in G, ev (t,y) g) = 0) :
    ∃ K, IsCompact K ∧ K ⊆ I ×ˢ region a b ∧ Supported K g ∧
      ∃ u v p, Correction (spatialAxes 2) K g u v p := by
  obtain ⟨w,S,hS,small,large⟩ := fit_support hab hc hg
  let s := system w S hS.isClosed
  have hz : s.raw [1,0] g = 0 := by
    apply Smooth.ext
    intro x
    rw [raw_two w hS small,map_zero]
    exact extend_zero hQ hg hm x.1
  obtain ⟨K,hK,hsk,hku,hw⟩ := two_wave s (compact_system w hS.isClosed hS)
    (hI.prod (open_region a b)) large small hz
  exact ⟨K,hK,hku,small.trans hsk,hw⟩

theorem normalized {K : Set (SpaceTime 2)} (hab : ∀ i, a i < b i)
    (hQ : region a b ⊆ G) (hK : IsCompact K) (hs : K ⊆ I ×ˢ region a b)
    {u : Smooth (SpaceTime 2)} (hu : Supported K u) :
    Vertical G K 0 (potential (spatialAxes 2).d 0 u) (-(spatialAxes 2).d 0 u)
      (∑ j, (spatialAxes 2).d j ((spatialAxes 2).d j u)) := by
  obtain ⟨hφ,hH,hp,he⟩ := (spatialAxes 2).vertical_representation 0 hK.isClosed hu
  refine ⟨hφ,hH,hp,he,fun t _ hy => boundary_derivative hQ hs hφ t hy,?_⟩
  intro t
  have hz := integral_derivative 0 [1,0] (by decide)
    (fun u {_} h => raw_two u h) hab hQ hK hs hu t
  simp only [map_neg,MeasureTheory.integral_neg,hz,neg_zero]

end
end NavierStokes.Stress.Line
