module

public import NavierStokes.Stress.BoxBalance

/-!
# The normalized potential in eq:vertpot for compact waves

The potential is a spatial derivative of a compactly supported function.
The zero integral follows on each time slice. Its whole spatial derivative
vanishes on the boundary, hence in particular the normal derivative does.
-/

@[expose] public section

namespace NavierStokes.Stress.BoxVolume

noncomputable section

open Smooth Set MeasureTheory

variable {d : ℕ} {a b : Fin d → ℝ} {I : Set ℝ} {G : Set (Space d)}
  {K : Set (SpaceTime d)}

theorem integral_derivative (v : Fin d) (js : List (Fin d)) (hv : v ∈ js)
    (raw : ∀ (w : Fin d → BoxWindow) {S : Set ℝ} (hc : IsCompact S)
      {f : Smooth (SpaceTime d)}, Supported (system w S hc.isClosed).K f →
      ∀ x, ev x ((system w S hc.isClosed).raw js f) = ∫ y : Space d, ev (x.1,y) f)
    (hab : ∀ i, a i < b i) (hQ : region a b ⊆ G)
    (hK : IsCompact K) (hs : K ⊆ I ×ˢ region a b)
    {ψ : Smooth (SpaceTime d)} (hψ : Supported K ψ) (t : ℝ) :
    (∫ y in G, ev (t,y) ((spatialAxes d).d v ψ)) = 0 := by
  obtain ⟨w, S, hc, small, large⟩ := fit_support hab hK hs
  let s := system w S hc.isClosed
  let f : BoxField s.K := ⟨ψ, Set.Subset.trans hψ small⟩
  have hd : Supported s.K ((spatialAxes d).d v ψ) := (s.d v f).property
  have hm : s.raw js ((spatialAxes d).d v ψ) = 0 :=
    congrArg Subtype.val (s.mass_d js hv f)
  rw [integral_region hQ (f := (spatialAxes d).d v ψ) (Set.Subset.trans hd large) t,
    ← raw w hc hd (t,0), hm, map_zero]

theorem boundary_derivative (hQ : region a b ⊆ G) (hs : K ⊆ I ×ˢ region a b)
    {φ : Smooth (SpaceTime d)} (hφ : Supported K φ) (t : ℝ)
    {y : Space d} (hy : y ∈ frontier G) (n : Space d) :
    fderiv ℝ φ.val (t,y) (0,n) = 0 := by
  have hd : Supported K (D (0,n) φ) := (tsupport_D _ _).trans hφ
  exact hd.off _ (fun h => hy.2 (interior_maximal hQ (open_region a b) (hs h).2))

/-- A solution of eq:vertpot supported in K, with zero directional derivative
in every spatial direction on the boundary. -/
structure Vertical (G : Set (Space d)) (K : Set (SpaceTime d)) (v : Fin d)
    (P : Fin d → Smooth (SpaceTime d)) (φ H : Smooth (SpaceTime d)) : Prop where
  suppφ : Supported K φ
  suppH : Supported K H
  field : ∀ i, P i = (spatialAxes d).d i φ + if i = v then H else 0
  poisson : (∑ i, (spatialAxes d).d i ((spatialAxes d).d i φ)) = -(spatialAxes d).d v H
  boundary : ∀ t : ℝ, ∀ y ∈ frontier G, ∀ n : Space d, fderiv ℝ φ.val (t,y) (0,n) = 0
  mean : ∀ t : ℝ, (∫ y in G, ev (t,y) φ) = 0

theorem vertical_mode (v : Fin d) (hQ : region a b ⊆ G)
    (hK : IsCompact K) (hs : K ⊆ I ×ˢ region a b)
    (hzero : ∀ {ψ : Smooth (SpaceTime d)}, Supported K ψ →
      ∀ t : ℝ, (∫ y in G, ev (t,y) ((spatialAxes d).d v ψ)) = 0)
    {J : Type*} [Fintype J] {w : StressFamily (SpaceTime d) (Fin d) J}
    {g : Fin d → Smooth (SpaceTime d)} (h : w.Valid (spatialAxes d) v K g)
    (N : ℝ) (l : J) :
    Vertical G K v (w.P N l) (-(spatialAxes d).d v (w.ψ N l))
      (∑ j, (spatialAxes d).d j ((spatialAxes d).d j (w.ψ N l))) := by
  obtain ⟨hφ, hH, heq, hp⟩ :=
    (spatialAxes d).vertical_representation v hK.isClosed (h.hψ N l)
  rw [h.eqP]
  refine ⟨hφ, hH, heq, hp, fun t _ hy => boundary_derivative hQ hs hφ t hy, ?_⟩
  intro t
  simp only [map_neg, integral_neg, hzero (h.hψ N l) t, neg_zero]

end
end NavierStokes.Stress.BoxVolume
