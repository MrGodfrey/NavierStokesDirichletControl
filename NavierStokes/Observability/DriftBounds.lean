module

public import NavierStokes.Observability.OpenCylinder
public import NavierStokes.Linear.WeightedGoal
import Mathlib.Tactic.Linarith

/-!
# Uniform spatial and temporal coefficient bounds on reflected slabs

A single bound controls every translated, time-reversed piece of a fixed
smooth drift. The time derivative includes the reflection's minus sign.
-/

@[expose] public section

open Set MeasureTheory Filter InnerProductSpace
open scoped ContDiff Topology RealInnerProductSpace

noncomputable section

namespace NavierStokes.Observability.Heat

variable {d : ℕ} {D : Domain d}

open Linear

variable {p q a l M t : ℝ} {B : Background d}

def columns (B : Background d) (t : ℝ) : Components d := fun i x => B.field (t,x) i

theorem columns_regular (B : Background d) {I : Set ℝ} (hi : IsOpen I) (i : Fin d) :
    Regular I (fun t => columns B t i) :=
  ⟨hi,fun _ _ _ => ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp B.smooth).contDiffAt⟩

theorem columns_time (B : Background d) (a l t : ℝ) (i : Fin d) :
    componentTime (columns (B.onSlab a l)) t i =
      fun x => -componentTime (columns B) (reflect 0 l t+a) i x := by
  funext x
  have hg := (columns_regular (B.onSlab a l) isOpen_univ i).time (mem_univ t) x
  have ht : HasDerivAt (fun s => reflect 0 l s+a) (-1) t :=
    ((hasDerivAt_id' t).const_sub (0+l)).add_const a
  have hf := (columns_regular B isOpen_univ i).time (mem_univ (reflect 0 l t+a)) x
  have he' := hf.comp t ht
  have he := hg.unique he'
  rw [mul_neg_one] at he
  exact he

structure DriftBounds (D : Domain d) (B : Background d) (l M : ℝ) : Prop where
  space : ∀ t ∈ Ioo 0 l, ∀ i, CoeffJet D 3 M (columns B t i)
  time : ∀ t ∈ Ioo 0 l, ∀ i, CoeffJet D 1 M (componentTime (columns B) t i)

theorem drift_bounds (D : Domain d) (B : Background d) (p q : ℝ) :
    ∃ M, ∀ a l : ℝ, p ≤ a → a+l ≤ q → DriftBounds D (B.onSlab a l) l M := by
  have he (i : Fin d) := columns_regular B isOpen_univ i
  choose C hC using fun i => UniformCoeff.time D 3 (he i) (subset_univ (Icc p q))
    (fun t : Icc p q => t.val) Subtype.property
  choose K hK using fun i => UniformCoeff.time D 1 (he i).time_smooth (subset_univ (Icc p q))
    (fun t : Icc p q => t.val) Subtype.property
  let M := ∑ i, (|C i| + |K i|)
  have hm (i : Fin d) : |C i| + |K i| ≤ M :=
    Finset.single_le_sum (f := fun j => |C j| + |K j|)
      (fun _ _ => add_nonneg (abs_nonneg _) (abs_nonneg _)) (Finset.mem_univ i)
  refine ⟨M,fun a l ha hb => ?_⟩
  have hi (t : ℝ) (ht : t ∈ Ioo 0 l) : reflect 0 l t + a ∈ Icc p q := by
    unfold reflect
    constructor <;> linarith only [ht.1,ht.2,ha,hb]
  constructor
  · intro t ht i
    have hh := hC i ⟨_,hi t ht⟩
    refine ⟨hh.smooth,fun m h x hx => (hh.le m h x hx).trans ?_⟩
    exact (le_abs_self _).trans ((le_add_of_nonneg_right (abs_nonneg _)).trans (hm i))
  · intro t ht i
    rw [columns_time]
    have hh := hK i ⟨_,hi t ht⟩
    refine ⟨hh.smooth.neg,fun m h x hx => ?_⟩
    rw [dirs_neg,abs_neg]
    exact (hh.le m h x hx).trans
      ((le_abs_self _).trans ((le_add_of_nonneg_left (abs_nonneg _)).trans (hm i)))

end NavierStokes.Observability.Heat
