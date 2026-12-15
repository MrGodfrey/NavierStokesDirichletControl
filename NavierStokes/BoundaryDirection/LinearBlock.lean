module

public import NavierStokes.BoundaryDirection.Linked
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # The linear coefficients of one travelling wave -/

@[expose] public section

open Set Filter
open scoped ContDiff RealInnerProductSpace Topology
noncomputable section

namespace NavierStokes.BoundaryDirection

open Domain Linear NormalWave NormalOuter

variable {d : ℕ} {D : Domain d} {T : D.TubeWidth} {J : Set ℝ} {K : Set (Point d)}
    {k n : ℕ} {B M : ℝ} {U : SpaceTime d → Point d}

structure LinearBlock (T : D.TubeWidth) (k : ℕ) (B : ℝ)
    (U : SpaceTime d → Point d) (v : Driver D J K) where
  speed : Active D J k v.velocity.uncurry B
  scalar : Active D J k v.F B
  main : Linked D J k B v.layer.uncurry
  geometry : Linked D J k B (curvature T U v.layer.uncurry)
  boundary : Linked D J k B (fun z => -along D main.outer.U z)
  first : Projected D J k B (mix U v.velocity.uncurry) 0
  second : Projected D J k B (mix U main.outer.U) 0

namespace LinearBlock

theorem tangent {V : SpaceTime d → Point d} (P : Projected D J k B V 0) :
    Tangent D J k P.U B :=
  ⟨⟨⟨P.smoothU,P.boundU⟩,P.zeroU⟩,P.normal⟩

private theorem absorb {X Y a : ℝ} (h : X ≤ Y) (ha : 0 ≤ a) :
    X*a ≤ Y*a := mul_le_mul_of_nonneg_right h ha

private theorem mix_uniform (D : Domain d) [NeZero d] (k : ℕ) :
    ∃ n : ℕ, ∀ {M : ℝ}, 0 ≤ M → ∃ C : ℝ, 0 ≤ C ∧ ∀ {J : Set ℝ} {U V : SpaceTime d → Point d} {B : ℝ},
      IsCompact J → ContDiff ℝ ∞ U → BoundOn D J n U M → ContDiff ℝ ∞ V →
      Quiet D J V → 0 ≤ B → OnClosure D n V B →
      Nonempty (Projected D J k (C*B) (mix U V) 0) := by
  obtain ⟨n,C,hC,h⟩ := projected_exists D k
  refine ⟨n+1,?_⟩
  intro M hM
  have hk : 0 ≤ mixCost n M := by unfold mixCost; positivity
  refine ⟨C*mixCost n M,by positivity,?_⟩
  intro J U V B hJ hU hu hV hz hB hv
  rw [mul_assoc]
  exact h J hJ _ (mix_smooth hU hV) (mix_off hJ hU hV hz) _ (mul_nonneg hk hB)
    (mix_bound hJ hU hV hz hu hv hM hB)

set_option maxHeartbeats 650000 in
theorem build_uniform [NeZero d] (T : D.TubeWidth) (k : ℕ) :
    ∃ n : ℕ, k ≤ n ∧ ∀ {M : ℝ}, 0 ≤ M → ∃ C : ℝ, 1 ≤ C ∧
      ∀ {J : Set ℝ} {K : Set (Point d)} {U : SpaceTime d → Point d}
        {v : Driver D J K} {B : ℝ}, IsCompact J → ContDiff ℝ ∞ U →
        BoundOn D J n U M → 0 ≤ B → v.Bound n B → Nonempty (LinearBlock T k (C*B) U v) := by
  obtain ⟨l,R,hl,hR,hr⟩ := Linked.build D k
  obtain ⟨m,hm⟩ := mix_uniform D k
  let q := max m (l+1)
  obtain ⟨n,C,hn,hC,hc⟩ := Linked.build D q
  obtain ⟨A,hA,ha⟩ := Driver.layer_bound D n
  have hq : k ≤ q := by unfold q;omega
  refine ⟨n+1,by omega,?_⟩
  intro M hM
  obtain ⟨P,hP,hp⟩ := hm hM
  obtain ⟨L,hL,hu⟩ := curvature_bound T l hM
  let G := max 1 (max (d : ℝ) (max (C*A) (max (R*(L*A)) (max (R*(C*A)) (max (P*d) (P*(C*A)))))))
  have hG : 1 ≤ G := le_max_left ..
  refine ⟨G,hG,?_⟩
  intro J K U v B hJ hs hU hB hv
  have h₀ : Tangent D J n v.layer.uncurry (A*B) := ⟨ha hv,fun t _ hx => v.tangent t hx⟩
  have hv' := hv.velocity
  have hq' : m ≤ q := le_max_left ..
  have hL' : l+1 ≤ q := le_max_right ..
  have hM' : BoundOn D J m U M := fun t ht x hx => (hU _ ht _ hx).lower (by omega)
  have hi : BoundOn D J (l+1) U M := fun t ht x hx => (hU _ ht _ hx).lower (by omega)
  obtain ⟨X⟩ := hc hJ (mul_nonneg hA hB) h₀
  obtain ⟨Y⟩ := hr hJ (by positivity)
    (hu hJ hs hi (mul_nonneg hA hB) (h₀.lower (by omega)))
  have hC' := zero_le_one.trans hC
  obtain ⟨Z⟩ := hr hJ (by positivity) (X.repair.neg.lower (by omega : l ≤ q))
  obtain ⟨Q⟩ := hp hJ hs hM' hv'.smooth hv'.off (by positivity)
    (hv'.lower (by omega : m ≤ n)).bound
  obtain ⟨S⟩ := hp hJ hs hM' X.outer.smoothU X.outer.zeroU (by positivity)
    (X.outer.active.lower hq').bound
  have h₁ : C*(A*B) ≤ G*B := by rw [← mul_assoc]; apply absorb _ hB; unfold G;grind
  have h₂ : R*(L*(A*B)) ≤ G*B := by rw [← mul_assoc L,← mul_assoc]; apply absorb _ hB; unfold G;grind
  have h₃ : R*(C*(A*B)) ≤ G*B := by rw [← mul_assoc C,← mul_assoc]; apply absorb _ hB; unfold G;grind
  have h₄ : P*(d*B) ≤ G*B := by rw [← mul_assoc]; apply absorb _ hB; unfold G;grind
  have h₅ : P*(C*(A*B)) ≤ G*B := by rw [← mul_assoc C,← mul_assoc]; apply absorb _ hB; unfold G;grind
  exact ⟨⟨(hv'.lower (by omega)).mono (absorb (by unfold G;grind) hB),
    (hv.scalar.lower (by omega)).mono (le_mul_of_one_le_left hB hG),
    X.weaken hq h₁,Y.weaken le_rfl h₂,Z.weaken le_rfl h₃,
    weakenProjected Q le_rfl h₄,weakenProjected S le_rfl h₅⟩⟩

theorem build [NeZero d] (T : D.TubeWidth) (k : ℕ) (hM : 0 ≤ M) :
    ∃ (n : ℕ) (C : ℝ), k ≤ n ∧ 1 ≤ C ∧
      ∀ {J : Set ℝ} {K : Set (Point d)} {U : SpaceTime d → Point d}
        {v : Driver D J K} {B : ℝ}, IsCompact J → ContDiff ℝ ∞ U →
        BoundOn D J n U M → 0 ≤ B → v.Bound n B → Nonempty (LinearBlock T k (C*B) U v) := by
  obtain ⟨n,hn,H⟩ := build_uniform T k
  obtain ⟨C,hC,h⟩ := H hM
  exact ⟨n,C,hn,hC,h⟩

end LinearBlock
end NavierStokes.BoundaryDirection
