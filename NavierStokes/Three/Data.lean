module

public import NavierStokes.Three.Mean

/-! Common quantitative data used by the physical response and the dual estimate. -/

@[expose] public section

open Set Filter MeasureTheory
open scoped RealInnerProductSpace Distributions ContDiff
noncomputable section

namespace NavierStokes.Three

open Domain Stress.External.Rigid

variable {D : Domain 3} {Q : Set (Point 3)} {ι J : Type}

open Linear Linear.Smoothing Real

variable {a b δ A B : ℝ} {k : ℕ}

open Stress Stress.Line Stress.Osc

variable [Fintype ι] [Fintype J] {I : Set ℝ}

structure Data (M : Exterior D Q ι) (T : D.TubeWidth) (k : ℕ) (B δ : ℝ)
    (α : ι → Smooth ℝ) (W : J → Wave D I Q 2)
    (f g : Fin 3 → Smooth (SpaceTime 3)) (p F : Smooth (SpaceTime 3))
    (E : Fin 3 → Smooth (SpaceTime 3)) : Prop where
  source : ∀ i, Inside (I ×ˢ Q) (f i)
  full : ∀ i, Full k (f i).val (B^2)
  compact : ∀ i, HasCompactSupport (α i).val
  support : ∀ i, tsupport (α i).val ⊆ I
  slow : ∀ i t, JetBound k (α i).val t B
  balance : M.Balance T α δ f g
  inner : CompactData k B δ g W p F E

namespace Data

variable {M : Exterior D Q ι} {T : D.TubeWidth} {α : ι → Smooth ℝ} {W : J → Wave D I Q 2}
    {f g E : Fin 3 → Smooth (SpaceTime 3)} {p F : Smooth (SpaceTime 3)}

theorem lower (h : Data M T k B δ α W f g p F E) {j : ℕ} (hj : j ≤ k) :
    Data M T j B δ α W f g p F E :=
  ⟨h.source,fun i => (h.full i).lower hj,h.compact,h.support,
    fun i t => (h.slow i t).lower hj,h.balance,h.inner.lower hj⟩

theorem inside (h : Data M T k B δ α W f g p F E) (l : J → ℕ) :
    Inside (I ×ˢ Q) (M.control α δ l W F) :=
  M.control_inside α δ l W h.inner.control h.compact h.support

end Data

end NavierStokes.Three
