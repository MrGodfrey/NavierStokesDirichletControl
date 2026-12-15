module

public import NavierStokes.Observability.PressurePair
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Uniform local pressure estimate on a family of solutions

The cutoff is fixed before the solution is chosen. After spatial
integration by parts a single constant controls the primitive and
the local pressure gradient together with the derivative correction.
-/

@[expose] public section

open Set MeasureTheory Filter InnerProductSpace
open scoped ContDiff Topology RealInnerProductSpace

noncomputable section

namespace NavierStokes.Observability.Heat

variable {d : ℕ} {D : Domain d}

variable {ι : Type*} {k : ℕ} {K : ι → ℝ} {p P : ι → Point d → ℝ}
    {B u T z Z : ι → Components d} {χ : Point d → ℝ} {W : Set (Point d)} {O : Domain d}

theorem uniform_components (hK : ∀ a, 0 ≤ K a)
    (h : ∀ i, UniformJet D k K (fun a => z a i)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a i, (∫ x, z a i x ^ 2 ∂D.bulk) ≤ C*K a := by
  choose C hC h using fun i => (h i).base
  exact ⟨∑ i, C i,Finset.sum_nonneg fun i _ => hC i,fun a i => (h i a).trans
    (mul_le_mul_of_nonneg_right (Finset.single_le_sum (f := C) (fun j _ => hC j)
      (Finset.mem_univ i)) (hK a))⟩

theorem uniform_test (hχ : ContDiff ℝ ∞ χ) (hp : UniformJet D (k+1) K p) (i : Fin d) :
    UniformJet D k K (fun a => pTest χ (p a) i) :=
  (hp.diff i).multiply (UniformCoeff.fixed D k hχ)

theorem uniform_transfer (hB : ∀ i, UniformCoeff D 1 (fun a => B a i))
    (hz : ∀ i, UniformJet D 2 K (fun a => z a i)) (i : Fin d) :
    UniformJet D 0 K (fun a => transfer (B a) (z a) i) := by
  have h (j : Fin d) := (((hz i).lower (by decide : 1 ≤ 2)).multiply (hB j)).diff j
  have h' (j : Fin d) := ((hz j).lower (by decide : 0 ≤ 2)).multiply ((hB i).diff j)
  exact UniformJet.sum _ (fun j => (h j).add (h' j))

theorem uniform_load (hB : ∀ i, UniformCoeff D 1 (fun a => B a i))
    (hz : ∀ i, UniformJet D 2 K (fun a => z a i))
    (hZ : ∀ i, UniformJet D 0 K (fun a => Z a i)) (i : Fin d) :
    UniformJet D 0 K (fun a => localLoad (B a) (z a) (Z a) i) :=
  ((hz i).lap.sub (uniform_transfer hB hz i)).add (hZ i)

theorem uniform_pair (hK : ∀ a, 0 ≤ K a) (hu : ∀ a i, ContDiff ℝ ∞ (u a i))
    (hz : ∀ i, UniformJet D k K (fun a => z a i))
    (hs : ∀ a i, ∀ x ∉ W, z a i x = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a,
      vecPair D (u a) (z a)^2 ≤ C * velocityObservation D W (u a) * K a := by
  obtain ⟨C,hC,h⟩ := uniform_components hK hz
  refine ⟨(d:ℝ)*C,by positivity,fun a => ?_⟩
  exact (vecPair_local (hu a) (fun i => (hz i).smooth a) (hs a) (h a)).trans_eq (by ring)

theorem uniform_criterion [NeZero d] (ho : O.carrier ⊆ D.carrier)
    (hW : W ⊆ D.carrier) (hχ : ContDiff ℝ ∞ χ) (hn : ∀ x, 0 ≤ χ x)
    (hc : ∀ x ∈ O.carrier, χ x = 1) (hs : tsupport χ ⊆ W)
    (hK : ∀ a, 0 ≤ K a) (hB : ∀ i, UniformCoeff D 1 (fun a => B a i))
    (hu : ∀ a i, ContDiff ℝ ∞ (u a i)) (hT : ∀ a i, ContDiff ℝ ∞ (T a i))
    (hp : UniformJet D 3 K p) (hP : UniformJet D 1 K P)
    (he : ∀ a, PressureBalance D (B a) (u a) (T a) (p a)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a, ∃ E : ℝ,
      |vecPair D (u a) (pTest χ (p a))| ≤ E ∧
      (∫ x, ‖gradient (p a) x‖^2 ∂O.bulk) +
        (vecPair D (T a) (pTest χ (p a)) + vecPair D (u a) (pTest χ (P a))) ≤ E ∧
      E^2 ≤ C * velocityObservation D W (u a) * K a := by
  let z := fun a => pTest χ (p a)
  let Z := fun a => pTest χ (P a)
  have hz : ∀ i, UniformJet D 2 K (fun a => z a i) := uniform_test hχ hp
  have hZ : ∀ i, UniformJet D 0 K (fun a => Z a i) := uniform_test hχ hP
  have h₁ (a i) : tsupport (z a i) ⊆ W := (pTest_support χ _ i).trans hs
  have h₂ (a i) : tsupport (Z a i) ⊆ W := (pTest_support χ _ i).trans hs
  obtain ⟨C,hC,h⟩ := uniform_pair hK hu hz (W := W)
    (fun a i x hx => image_eq_zero_of_notMem_tsupport (mt (@h₁ a i x) hx))
  obtain ⟨M,hM,h'⟩ := uniform_pair hK hu (uniform_load hB hz hZ)
    (fun a => localLoad_vanish (B a) (fun i => (hz i).smooth a) (h₁ a) (h₂ a))
  refine ⟨2*(C+M),by positivity,fun a => ?_⟩
  let b := vecPair D (u a) (z a)
  let b' := vecPair D (u a) (localLoad (B a) (z a) (Z a))
  have hBa (i) : ContDiff ℝ ∞ (B a i) := by
    obtain ⟨_,hco⟩ := hB i
    exact (hco a).smooth
  have hE := local_criterion ho hχ hn hc (hs.trans hW) hBa (hu a) (hT a)
    (hp.smooth a) (fun i => (hZ i).smooth a) (he a)
  refine ⟨|b|+|b'|,le_add_of_nonneg_right (abs_nonneg _),
    hE.trans ((le_abs_self b').trans (le_add_of_nonneg_left (abs_nonneg _))),?_⟩
  have hx : (|b|+|b'|)^2 ≤ 2*(b^2+b'^2) := by
    linarith only [sq_nonneg (|b|-|b'|),sq_abs b,sq_abs b']
  refine hx.trans ?_
  exact (mul_le_mul_of_nonneg_left (add_le_add (h a) (h' a))
    (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)

end NavierStokes.Observability.Heat
