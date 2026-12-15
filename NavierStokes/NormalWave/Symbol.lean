module

public import NavierStokes.NormalWave.ErrorEstimate
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The harmonic normal symbol on any compact directional patch

The constants are independent of the time support, the amplitude bound and the frequency.
All jet bounds are ambient space-time bounds. The control is supported in the given patch
and has exactly zero flux at every time.
-/

@[expose] public section

open Set Filter
open scoped ContDiff RealInnerProductSpace Topology

noncomputable section

namespace NavierStokes.NormalWave

variable {d : ℕ}

open Linear Domain

variable {D : Domain d}

theorem mode_exists [NeZero d] (T : D.TubeWidth) {e x : Point d} {K : Set (Point d)}
    (hx : x ∈ frontier D.carrier) (hi : x ∈ interior K) (hc : IsCompact K)
    (hs : K ⊆ patch T e) (he : ‖e‖ = 1) (k : ℕ) :
    ∃ (n : ℕ) (C : ℝ), 1 ≤ C ∧ ∀ (I : Set ℝ), IsCompact I →
    ∀ (a : SpaceTime d → ℝ), ContDiff ℝ ∞ a → tsupport a ⊆ I ×ˢ K →
    ∀ B : ℝ, 1 ≤ B → Bounded n a B → ∀ M : ℝ, 1 ≤ M →
      Nonempty (Mode D e a k (I ×ˢ K) (C*B*M^n) (C*B^2*M⁻¹)) := by
  obtain ⟨V,A,hA,hv,heq⟩ := direction_extension T hc hs he k
  obtain ⟨n,C,hk,hC,hpair⟩ := pair_exists T hx hi hc hs he k
  obtain ⟨W,hW,hw⟩ := error_estimate e V hA hv
  let Z := max C (W*C^2)
  have hCZ : C ≤ Z := le_max_left _ _
  refine ⟨n,Z,hC.trans hCZ,?_⟩
  intro I hI a ha hsupp B hB hb M hM
  obtain ⟨Y⟩ := hpair I hI a ha hsupp B hB hb M hM
  have h₁ : C*B*M^n ≤ Z*B*M^n := by gcongr
  have h₂ : Envelope D k a (C*B) :=
    ⟨ha,fun z _ => ((hb z).lower hk).mono (le_mul_of_one_le_left (by positivity) hC)⟩
  have h₃ : Envelope D k (Y.error V) (Z*B^2*M⁻¹) := by
    apply (hw hM (by positivity) h₂ Y).mono
    rw [mul_pow,← mul_assoc W]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg B)) (by positivity)
  refine ⟨Y.u.F,Y.v.F,Y.u.p,Y.v.p,Y.error V,Y.u.smoothF,Y.v.smoothF,Y.u.smoothP,Y.v.smoothP,
    h₃.smooth,Y.u.support,Y.v.support,fun z => (Y.u.boundF z).mono h₁,
    fun z => (Y.v.boundF z).mono h₁,fun z hz => (Y.u.boundP z hz).mono h₁,
    fun z hz => (Y.v.boundP z hz).mono h₁,h₃.bound,
    total_flux D Y.u.smoothP Y.u.equation Y.u.normal,
    total_flux D Y.v.smoothP Y.v.equation Y.v.normal,
    Y.u.equation,Y.v.equation,Y.u.normal,Y.v.normal,Y.u.zeroF,Y.v.zeroF,Y.u.zeroP,Y.v.zeroP,
    fun t ht _ hy => Y.error_zero V t ht hy,fun t _ hy => Y.interaction V ?_ t hy⟩
  intro s y hy i
  by_cases h : a (s,y) = 0
  · simp [h]
  rw [heq s y (hsupp (subset_tsupport a h)).2 hy i]

end NavierStokes.NormalWave
