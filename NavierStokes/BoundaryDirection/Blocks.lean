module

public import NavierStokes.BoundaryDirection.LinearBlock
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # Uniform construction of all spatial amplitudes before choosing the layer width -/

@[expose] public section

open Set Filter
open scoped ContDiff RealInnerProductSpace Topology
noncomputable section

namespace NavierStokes.BoundaryDirection

open Linear NormalWave NormalOuter

variable {d : ℕ} {D : Domain d} {T : D.TubeWidth} {J : Set ℝ} {K : Set (Point d)}
    {k n : ℕ} {A B M : ℝ} {U : SpaceTime d → Point d} {ι : Type}

def LinearBlock.weaken {v : Driver D J K} (P : LinearBlock T n A U v)
    (hn : k ≤ n) (hab : A ≤ B) : LinearBlock T k B U v where
  speed := (P.speed.lower hn).mono hab
  scalar := (P.scalar.lower hn).mono hab
  main := P.main.weaken hn hab
  geometry := P.geometry.weaken hn hab
  boundary := P.boundary.weaken hn hab
  first := weakenProjected P.first hn hab
  second := weakenProjected P.second hn hab

def quad (u v : Driver D J K) (z : SpaceTime d) :=
  v.F z • u.layer z.1 z.2

def cube (u v w : Driver D J K) (z : SpaceTime d) :=
  w.F z • quad u v z

structure Blocks (T : D.TubeWidth) (k : ℕ) (M B : ℝ)
    (U : SpaceTime d → Point d) (v : ι → Driver D J K) where
  compact : IsCompact J
  smooth : ContDiff ℝ ∞ U
  bound : BoundOn D J k U M
  positive : 1 ≤ M
  nonneg : 0 ≤ B
  line : ∀ i, LinearBlock T k (M*B) U (v i)
  quadratic : ∀ i j, Linked D J k (M*B^2) (quad (v i) (v j))
  cubic : ∀ i j l, Linked D J k (M*B^3) (cube (v i) (v j) (v l))

namespace Blocks

theorem build_uniform [NeZero d] (T : D.TubeWidth) (k : ℕ) :
    ∃ n : ℕ, k ≤ n ∧ ∀ {M : ℝ}, 0 ≤ M → ∃ C : ℝ, 1 ≤ C ∧
      ∀ {J : Set ℝ} {K : Set (Point d)} {U : SpaceTime d → Point d}
        {v : ι → Driver D J K} {B : ℝ}, IsCompact J → ContDiff ℝ ∞ U →
        BoundOn D J n U M → 0 ≤ B → (∀ i, (v i).Bound n B) →
          Nonempty (Blocks T k C B U v) := by
  obtain ⟨l,R,hl,hR,hr⟩ := Linked.build D k
  obtain ⟨n,hn,H⟩ := LinearBlock.build_uniform T l
  refine ⟨n,hl.trans hn,?_⟩
  intro M hM
  obtain ⟨C,hC,hc⟩ := H hM
  have hp := factor_nonneg d l
  let P := factor d l * C * C
  let Q := factor d l * C * P
  let L := max M (max C (max (R*P) (R*Q)))
  have h₁ : M ≤ L := le_max_left ..
  have h₂ : C ≤ L := (le_max_left ..).trans (le_max_right ..)
  have h₃ : R*P ≤ L := (le_max_left ..).trans ((le_max_right ..).trans (le_max_right ..))
  have h₄ : R*Q ≤ L := (le_max_right ..).trans ((le_max_right ..).trans (le_max_right ..))
  have hL := hC.trans h₂
  refine ⟨L,hL,?_⟩
  intro J K U v B hJ hu hm hB hv
  let X (i : ι) := Classical.choice (hc hJ hu hm hB (hv i))
  have hq (i j) : Tangent D J l (quad (v i) (v j)) (P*B^2) :=
    ((X i).main.main.weight (X j).scalar).mono (le_of_eq (by unfold P;ring))
  have hw (i j m) : Tangent D J l (cube (v i) (v j) (v m)) (Q*B^3) :=
    ((hq i j).weight (X m).scalar).mono (le_of_eq (by unfold Q;ring))
  refine ⟨⟨hJ,hu,fun t ht x hx => ((hm t ht x hx).lower (hl.trans hn)).mono h₁,hL,hB,
    fun i => (X i).weaken hl (mul_le_mul_of_nonneg_right h₂ hB),?_,?_⟩⟩
  · intro i j
    have hP : 0 ≤ P := by unfold P;positivity
    exact (Classical.choice (hr hJ (by positivity) (hq i j))).weaken le_rfl
      (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right h₃ (by positivity))
  intro i j m
  have hQ : 0 ≤ Q := by unfold Q P;positivity
  exact (Classical.choice (hr hJ (by positivity) (hw i j m))).weaken le_rfl
    (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right h₄ (by positivity))

theorem build [NeZero d] (T : D.TubeWidth) (k : ℕ) (hM : 0 ≤ M) :
    ∃ (n : ℕ) (C : ℝ), k ≤ n ∧ 1 ≤ C ∧
      ∀ {J : Set ℝ} {K : Set (Point d)} {U : SpaceTime d → Point d}
        {v : ι → Driver D J K} {B : ℝ}, IsCompact J → ContDiff ℝ ∞ U →
        BoundOn D J n U M → 0 ≤ B → (∀ i, (v i).Bound n B) →
          Nonempty (Blocks T k C B U v) := by
  obtain ⟨n,hn,H⟩ := build_uniform (ι := ι) T k
  obtain ⟨C,hC,h⟩ := H hM
  exact ⟨n,C,hn,hC,h⟩

end Blocks
end NavierStokes.BoundaryDirection
