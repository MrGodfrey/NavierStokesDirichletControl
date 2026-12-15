module

public import NavierStokes.Layers.OuterMix
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Mode-by-mode cancellation and the vanished mean of the mixed term -/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
noncomputable section

namespace NavierStokes.Layers

open Domain Domain.TubeWidth

variable {d : ℕ} {J K : Type} {ε κ t θ : ℝ}

variable {D : Domain d} {n : J → ℕ} {A : J → Flow d}
  {b : FourierSum d K} {c : FourierSum d J} {U Z : Flow d}

def cosineModes (n : J → ℕ) (A : J → Flow d) (hA : ∀ i, ContDiff ℝ ∞ (A i).uncurry) :
    FourierSum d J where
  F := A
  g i := wave (n i) 1
  smooth := hA
  trig _ := .basic _ _

theorem cosineModes_eval [Fintype J] (hA : ∀ i, ContDiff ℝ ∞ (A i).uncurry)
    (t θ : ℝ) (x : Point d) :
    (cosineModes n A hA).eval t θ x = cosineSum n A t θ x := by
  simp [cosineModes,FourierSum.eval,cosineSum,wave,phase,Complex.exp_re]

def negSine (n : ℕ) := wave n (Complex.I / (n:ℂ))

theorem negSine_deriv {n : ℕ} (hn : 0 < n) (θ : ℝ) :
    HasDerivAt (negSine n) (-wave n 1 θ) θ := by
  have h := wave_deriv n (Complex.I / (n:ℂ)) θ
  have h0 : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have he : Complex.I / (n:ℂ) * ((n:ℤ) * Complex.I) = -1 := by
    push_cast
    rw [← mul_assoc,div_mul_cancel₀ _ h0,Complex.I_mul_I]
  rw [he,show wave (n:ℤ) (-1) θ = -wave n 1 θ by simp [wave]] at h
  exact h

theorem negSine_avg {n m : ℕ} (hn : 0 < n) (hm : 0 < m) :
    avg (fun θ => wave n 1 θ * negSine m θ) = 0 := by
  unfold negSine
  rw [avg_wave_mul (by exact_mod_cast hn) (by exact_mod_cast hm)]
  simp [Complex.div_re]

/-- Projection in space and negative primitive in the fast angle. -/
structure Cancellation (D : Domain d) (ε : ℝ) (H : FourierSum d J) where
  c : FourierSum d J
  q : J → ℝ → Point d → ℝ
  tangent : D.OuterTangent ε c
  pressure : ∀ i, ContDiff ℝ ∞ (q i).uncurry
  support : ∀ i, tsupport (q i) ⊆ Ioo 0 ε
  split : ∀ i t x, H.F i t x = c.F i t x + gradient (q i t) x
  primitive : ∀ i θ, HasDerivAt (c.g i) (-H.g i θ) θ

variable [NeZero d] (T : D.TubeWidth)
  {H : FourierSum d J}

include T in
theorem cancellation_of_primitive (hH : H.Active ε)
    {g : J → ℝ → ℝ} (hg : ∀ i, Trig (g i))
    (hd : ∀ i θ, HasDerivAt (g i) (-H.g i θ) θ) :
    ∃ C : Cancellation D ε H, C.c.g = g := by
  let P := fun i => (outerProjection T (H.smooth i) (hH i)).some
  refine ⟨⟨⟨fun i => (P i).V,g,fun i => (P i).field,hg⟩,fun i => (P i).q,?_,
    fun i => (P i).pressure,fun i => (P i).scalar_support,
    fun i => (P i).split,hd⟩,rfl⟩
  exact fun i => ⟨(P i).support,fun t _ => ⟨(P i).sol t,(P i).tangent t⟩⟩

include T in
theorem cancellation (hH : H.Active ε) (hz : ∀ i, avg (H.g i) = 0) :
    Nonempty (Cancellation D ε H) := by
  obtain ⟨C,_⟩ := cancellation_of_primitive T hH
    (fun i => (H.trig i).primitive_spec.1.scale (-1)) (by
      intro i θ
      have h := ((H.trig i).primitive_spec.2.2 θ).const_mul (-1)
      rw [hz,sub_zero,neg_one_mul] at h
      exact h)
  exact ⟨C⟩

include T in
theorem first_cancellation (hn : ∀ i, 0 < n i)
    (hA : ∀ i, ContDiff ℝ ∞ (A i).uncurry) (hs : ∀ i, tsupport (A i) ⊆ Ioo 0 ε)
    (hU : ContDiff ℝ ∞ U.uncurry) :
    ∃ C : Cancellation D ε ((cosineModes n A hA).pair U hU),
      C.c.g = fun i => negSine (n i) :=
  cancellation_of_primitive T ((show (cosineModes n A hA).Active ε from hs).pair hU)
    (fun _ => .basic _ _) (fun i => negSine_deriv (hn i))

def orderZero (a : FourierSum d J) (b : FourierSum d K) (c : FourierSum d J)
    (U Z : Flow d) (hU : ContDiff ℝ ∞ U.uncurry) (hZ : ContDiff ℝ ∞ Z.uncurry) :
    FourierSum d (K ⊕ J × (J ⊕ Unit)) :=
  (b.pair U hU).append (a.cross (c.append (.single Z hZ)))

include T in
theorem second_cancellation (hn : ∀ i, 0 < n i)
    (hA : ∀ i, ContDiff ℝ ∞ (A i).uncurry) (hs : ∀ i, tsupport (A i) ⊆ Ioo 0 ε)
    (hU : ContDiff ℝ ∞ U.uncurry) (hZ : ContDiff ℝ ∞ Z.uncurry)
    (hb : D.OuterHarmonic ε b) (hz : ∀ i, avg (b.g i) = 0)
    (hc : c.g = fun i => negSine (n i)) :
    Nonempty (Cancellation D ε (orderZero (cosineModes n A hA) b c U Z hU hZ)) := by
  have h₁ : b.Active ε := fun i => (hb i).1
  have h₂ : (cosineModes n A hA).Active ε := hs
  apply cancellation T ((h₁.pair hU).append (h₂.cross _))
  rintro (i|⟨i,j|j⟩)
  · exact hz i
  · change avg (fun θ => wave (n i) 1 θ * c.g j θ) = 0
    rw [hc]
    exact negSine_avg (hn i) (hn j)
  · change avg (fun θ => wave (n i) 1 θ * 1) = 0
    simpa only [mul_one] using avg_wave_ne (n := (n i:ℤ)) (by exact_mod_cast (hn i).ne') 1

end NavierStokes.Layers
