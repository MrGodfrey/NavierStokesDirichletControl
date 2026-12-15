module

public import NavierStokes.NormalWave.Flux
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# An exact harmonic potential with compact normal flux

Remove a small Poisson correction. Its normal derivative is carried
through the chosen patch while the potential itself may be nonlocal.
-/

@[expose] public section

open Set Filter
open scoped ContDiff RealInnerProductSpace Topology

noncomputable section

namespace NavierStokes.NormalWave

variable {d : ℕ}

open Linear Domain MeasureTheory TopologicalSpace

variable {D : Domain d} {K U : Set (Point d)} {I : Set ℝ} {k : ℕ}
  {f v a p F : SpaceTime d → ℝ} {B C t : ℝ}

theorem total_flux [NeZero d] (D : Domain d) (hp : ContDiff ℝ ∞ p)
    (he : ∀ t x, x ∈ D.carrier → scalarLap (sectionAt p t) x = 0)
    (hn : ∀ t x, x ∈ frontier D.carrier →
      ⟪-D.normal x,gradient (sectionAt p t) x⟫ = F (t,x)) (t : ℝ) :
    (∫ x, F (t,x) ∂D.surface) = 0 := by
  have h₀ : (∫ x, Piola.div (gradient (sectionAt p t)) x ∂D.bulk) = 0 :=
    integral_eq_zero_of_ae ((ae_restrict_mem D.isOpen.measurableSet).mono fun _ hx => he t _ hx)
  have h₁ := Piola.gauss D (grad_smooth (section_smooth hp t))
  rw [h₀,mul_zero] at h₁
  rw [integral_congr_ae (D.ae_boundary.mono fun x hx => (hn t x hx).symm)]
  simp_rw [inner_neg_left]
  rw [integral_neg,h₁,neg_zero]

structure Harmonic (D : Domain d) (a : SpaceTime d → ℝ) (k : ℕ)
    (L : Set (SpaceTime d)) (R S : ℝ) (v : SpaceTime d → ℝ) where
  p : SpaceTime d → ℝ
  F : SpaceTime d → ℝ
  h : SpaceTime d → ℝ
  smoothP : ContDiff ℝ ∞ p
  smoothF : ContDiff ℝ ∞ F
  smoothH : ContDiff ℝ ∞ h
  support : tsupport F ⊆ L
  boundP : OnClosure D k p R
  boundF : Bounded k F R
  boundH : OnClosure D (k+1) h S
  equation : ∀ t x, x ∈ D.carrier → scalarLap (sectionAt p t) x = 0
  normal : ∀ t x, x ∈ frontier D.carrier →
    ⟪-D.normal x,gradient (sectionAt p t) x⟫ = F (t,x)
  zeroF : ∀ t, (∀ y, a (t,y) = 0) → ∀ x, F (t,x) = 0
  zeroP : ∀ t, (∀ y, a (t,y) = 0) → ∀ x ∈ closure D.carrier, p (t,x) = 0
  zeroH : ∀ t, (∀ y, a (t,y) = 0) → ∀ x ∈ closure D.carrier, h (t,x) = 0
  identity : ∀ t x i, gradient (sectionAt p t) x i =
    gradient (sectionAt v t) x i - spatial i h (t,x)

def restore (H : Port D U) (hf : ContDiff ℝ ∞ f) (z : SpaceTime d) :=
  mass D hf z.1 * H.density z.2

theorem restore_smooth (H : Port D U) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (restore H hf) :=
  ((mass_smooth D hf).comp contDiff_fst).mul (H.regular.comp contDiff_snd)

theorem restore_zero (H : Port D U) (hf : ContDiff ℝ ∞ f) (hz : ∀ y, f (t,y) = 0)
    (x : Point d) : restore H hf (t,x) = 0 := by simp [restore,mass_eq,hz]

theorem restore_support (H : Port D U) (hf : ContDiff ℝ ∞ f)
    (hi : IsClosed I) (hk : IsClosed K) (hu : U ⊆ K) (hs : tsupport f ⊆ I ×ˢ K) :
    tsupport (restore H hf) ⊆ I ×ˢ K := by
  refine closure_minimal ?_ (hi.prod hk)
  rintro ⟨t,x⟩ hz
  constructor
  · by_contra ht
    exact hz (restore_zero H hf (fun y => image_eq_zero_of_notMem_tsupport
      fun h => ht (hs h).1) x)
  apply hu
  apply H.support
  exact subset_tsupport _ (show H.density x ≠ 0 from fun h => hz (by simp [restore,h]))

theorem restore_bound (H : Port D U) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {f : SpaceTime d → ℝ} (hf : ContDiff ℝ ∞ f)
      {B : ℝ}, Bounded k f B → Bounded k (restore H hf) (C*B) := by
  obtain ⟨A,hA,ha⟩ := fixed_bound H.regular H.compact k
  refine ⟨2^k * volume.real D.carrier * A,by positivity,?_⟩
  intro f h B hb z
  exact (jet_real_mul ((mass_smooth D h).comp contDiff_fst) (H.regular.comp contDiff_snd)
    (mass_st D h hb z) (ha z)).mono (by ring_nf; exact le_rfl)

end NavierStokes.NormalWave
