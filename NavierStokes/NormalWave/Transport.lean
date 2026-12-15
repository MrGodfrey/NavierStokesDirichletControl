module

public import NavierStokes.NormalWave.LocalOp
public import NavierStokes.NormalWave.Phase
import Mathlib.Tactic.Ring

/-!
# Solving the amplitude transport equations to finite order

The prescribed wall values are unchanged. The remainder at each order
is a finite differential operator independent of the frequency.
-/

@[expose] public section

open Set Filter
open scoped ContDiff RealInnerProductSpace Topology

noncomputable section

namespace NavierStokes.NormalWave

variable {d : ℕ}

variable {S : Set (Point d)} {A B : Operator d} {p r : Scalar d}

theorem match_transport (hp : Smooth S p) (hr : Smooth S r)
    (hz : ∀ x ∈ S, r x = 0) (ht : ∀ᶠ x in 𝓝ˢ S, pair p r x ≠ 0)
    (hA : LocalOp S A) (hB : LocalOp S B) (m : ℕ) :
    ∃ U V : Operator d, LocalOp S U ∧ LocalOp S V ∧ (∀ u, EqOn (U u) (A u) S) ∧
      ∀ᶠ x in 𝓝ˢ S, ∀ u, ContDiffAt ℝ ∞ u x →
        transport p (U u) x + B u x = r x ^ m * V u x := by
  induction m with
  | zero =>
    exact ⟨A,_,hA,(hA.drift hp).add hB,fun _ _ _ => rfl,
      Eventually.of_forall fun _ _ _ => by rw [pow_zero,one_mul]⟩
  | succ k ih =>
    obtain ⟨U,V,hU,hV,hu,hv⟩ := ih
    let C : Operator d := fun u => cancel p r (V u) k
    have hC : LocalOp S C := hV.correction hp hr ht k
    have hpow : Smooth S (fun x => r x ^ (k+1)) := hr.mono fun _ hx => hx.pow _
    refine ⟨_,_,hU.add (LocalOp.mul hpow hC),hC.drift hp,?_,?_⟩
    · intro u x hx
      simp [hz x hx,hu u hx]
    filter_upwards [hv,hU.smooth,hC.smooth,hr,ht] with x h₁ h₂ h₃ h₄ h₅ u hu'
    rw [transport_add (h₂ u hu') ((h₄.pow _).mul (h₃ u hu')),
      transport_power h₄ (h₃ u hu'),add_right_comm, h₁ u hu']
    have hc : V u x + 2 * (k+1 : ℂ) * C u x * pair p r x = 0 := cancel_eq h₅ k
    rw [eq_neg_of_add_eq_zero_left hc]
    ring

structure Expansion (S : Set (Point d)) (p r : Scalar d) (m : ℕ) where
  coeff : ℕ → Operator d
  error : ℕ → Operator d
  coeff_local : ∀ j, LocalOp S (coeff j)
  error_local : ∀ j, LocalOp S (error j)
  leading : ∀ u, EqOn (coeff 0 u) u S
  higher : ∀ j u, EqOn (coeff (j+1) u) 0 S
  principal : ∀ᶠ x in 𝓝ˢ S, ∀ u, ContDiffAt ℝ ∞ u x →
    transport p (coeff 0 u) x = r x ^ m * error 0 u x
  next : ∀ j, ∀ᶠ x in 𝓝ˢ S, ∀ u, ContDiffAt ℝ ∞ u x →
    transport p (coeff (j+1) u) x + lap (coeff j u) x = r x ^ m * error (j+1) u x

theorem expansion_exists {D : Domain d} {T : D.TubeWidth} {e : Point d} {n : ℕ}
    (P : Phase T e S n) (m : ℕ) : Nonempty (Expansion S P.val (depth T) m) := by
  have hr : Smooth S (depth T) :=
    (patch_near P.patch_mem).mono fun _ hx => depth_smooth T hx.1
  have hz : ∀ x ∈ S, depth T x = 0 := fun _ hx => by simp [depth,T.depth_wall (P.wall hx)]
  obtain ⟨A,V,hA,hV,h₀,h₁⟩ := match_transport P.smooth hr hz P.transverse
    LocalOp.input LocalOp.zero m
  let R := {U : Operator d // LocalOp S U}
  have step (U : R) : ∃ W Z : R, (∀ u, EqOn (W.val u) 0 S) ∧ ∀ᶠ x in 𝓝ˢ S,
      ∀ u, ContDiffAt ℝ ∞ u x →
        transport P.val (W.val u) x + lap (U.val u) x = depth T x ^ m * Z.val u x := by
    obtain ⟨W,Z,hW,hZ,h₂,h₃⟩ := match_transport P.smooth hr hz P.transverse
      LocalOp.zero U.property.laplace m
    exact ⟨⟨W,hW⟩,⟨Z,hZ⟩,h₂,h₃⟩
  choose W Z hWZ using step
  let F : ℕ → R × R := Nat.rec (⟨A,hA⟩,⟨V,hV⟩) fun _ a => (W a.1,Z a.1)
  refine ⟨⟨fun j => (F j).1.val,fun j => (F j).2.val,fun j => (F j).1.property,
    fun j => (F j).2.property,h₀,fun j => (hWZ (F j).1).1,?_,fun j => (hWZ (F j).1).2⟩⟩
  filter_upwards [h₁] with x hx u hu
  exact (add_zero _).symm.trans (hx u hu)

end NavierStokes.NormalWave
