module

public import NavierStokes.BoundaryDirection.WaveThermal
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # The principal heat terms produced by quadratic and cubic interactions -/

@[expose] public section

open Set Filter
open scoped ContDiff RealInnerProductSpace Topology
noncomputable section

namespace NavierStokes.BoundaryDirection

open Domain Linear NormalWave Layers

variable {d : ℕ} {D : Domain d} {T : D.TubeWidth} {J I : Set ℝ} {K : Set (Point d)}
    {k : ℕ} {M B δ : ℝ} {U : SpaceTime d → Point d} {ι : Type} [Fintype ι]
    (v : ι → Driver D J K) (a : ι → Tone) (s : T.Sample I)

def firstSlope := ∑ i, dz (a i).first s.z s.angle • T.mainWeight ((v i).layer s.t) s.x

def secondSlope := ∑ i, ∑ j, dz ((a i).second (a j)) s.z s.angle •
  T.mainWeight (sectionAt (quad (v i) (v j)) s.t) s.x

def normalSpeed := ∑ j, (a j).signal s.angle * (v j).F (s.t,T.foot s.x)

theorem thermal_profile (b : Point d → Point d) (u : ℝ) :
    ∑ j, (-(u*(a j).signal s.angle)) •
        T.mainWeight (fun y => (v j).F (s.t,y) • b y) s.x =
      (-normalSpeed v a s) • (u • T.mainWeight b s.x) := by
  rw [normalSpeed,← Finset.sum_neg_distrib,Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro i _
  rw [main_transport (a := fun y => (v i).F (s.t,y)) (b := b) s.tube]
  module

theorem quadratic_profile :
    ∑ i, ∑ j, heat ((a i).second (a j)) s.z s.angle •
        T.mainWeight (sectionAt (quad (v i) (v j)) s.t) s.x =
      (-normalSpeed v a s) • firstSlope v a s := by
  rw [firstSlope,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Tone.second_heat]
  exact thermal_profile v a s ((v i).layer s.t) _

theorem cubic_profile :
    ∑ i, ∑ j, ∑ l, heat ((a i).third (a j) (a l)) s.z s.angle •
        T.mainWeight (sectionAt (cube (v i) (v j) (v l)) s.t) s.x =
      (-normalSpeed v a s) • secondSlope v a s := by
  rw [secondSlope,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [Tone.third_heat]
  exact thermal_profile v a s (sectionAt (quad (v i) (v j)) s.t) _

def HeatEvent (T : D.TubeWidth) (f : Profile) (p : ℝ × ℝ) : Prop :=
  ∀ {J : Set ℝ} {k : ℕ} {B : ℝ} {F : SpaceTime d → Point d},
    3 ≤ k → 0 ≤ B → ∀ X : Linked D J k B F, ∀ {I : Set ℝ} (s : T.Sample I),
      Thermal s (X.closed T f s.δ)
        (heat f s.z s.angle • T.mainWeight (sectionAt F s.t) s.x) (2 * (major p s.z * B))

namespace Blocks

variable {v a s}

theorem heat_second {p : ℝ × ℝ} (h : ∀ i j, HeatEvent T ((a i).second (a j)) p)
    (X : Blocks T k M B U v) (hk : 3 ≤ k) (s : T.Sample I) :
    Thermal s (X.second a s.δ) ((-normalSpeed v a s) • firstSlope v a s)
      (Fintype.card ι*(Fintype.card ι*(2*(major p s.z * (M*B^2))))) := by
  have hm := zero_le_one.trans X.positive
  rw [← quadratic_profile]
  exact .sum fun i => .sum fun j => h i j hk (by positivity) (X.quadratic i j) s

theorem heat_third {p : ℝ × ℝ} (h : ∀ i j l, HeatEvent T ((a i).third (a j) (a l)) p)
    (X : Blocks T k M B U v) (hk : 3 ≤ k) (s : T.Sample I) :
    Thermal s (X.third a s.δ) ((-normalSpeed v a s) • secondSlope v a s)
      (Fintype.card ι*(Fintype.card ι*(Fintype.card ι*(2*(major p s.z * (M*B^3)))))) := by
  have hm := zero_le_one.trans X.positive
  have hb := X.nonneg
  rw [← cubic_profile]
  exact .sum fun i => .sum fun j => .sum fun l =>
    h i j l hk (by positivity) (X.cubic i j l) s

end Blocks
end NavierStokes.BoundaryDirection
