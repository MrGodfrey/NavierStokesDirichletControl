module

public import NavierStokes.Three.Signal
public import NavierStokes.Linear.SmoothingBounds

/-! Compact profiles with separate costs for fast spatial and slow temporal derivatives. -/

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

variable {I : Set ℝ} {h : ℝ}

structure CompactBounds (k : ℕ) (B δ : ℝ) (W : Wave D I Q 2) : Prop where
  spatial : tsupport W.A.uncurry ⊆ I ×ˢ Q
  input : ∀ j ≤ k, Full j W.H.val (B*δ⁻¹^j)
  slow : ∀ t x, JetBound k (fun s => W.H.val (s,x)) t B
  velocity : ∀ t x, JetBound k (fun s => W.A s x) t B
  gradient : Full 1 W.A.uncurry (B*δ⁻¹)
  heat : ∀ t x, JetBound k (fun s => (scalarHeat W.H).val (s,x)) t (B*δ⁻¹^2)
  fullA : ∀ j ≤ k, Full j W.A.uncurry (B*δ⁻¹^j)

theorem CompactBounds.lower {W : Wave D I Q 2} {j : ℕ} (hw : CompactBounds k B δ W)
    (hj : j ≤ k) : CompactBounds j B δ W :=
  ⟨hw.spatial,fun l hl => hw.input l (hl.trans hj),fun t x => (hw.slow t x).lower hj,
    fun t x => (hw.velocity t x).lower hj,hw.gradient,fun t x => (hw.heat t x).lower hj,
    fun l hl => hw.fullA l (hl.trans hj)⟩

structure CompactData [Fintype J] (k : ℕ) (B δ : ℝ) (g : Fin 3 → Smooth (SpaceTime 3))
    (W : J → Wave D I Q 2) (p F : Smooth (SpaceTime 3)) (E : Fin 3 → Smooth (SpaceTime 3)) :
    Prop where
  wave : ∀ j, CompactBounds k B δ (W j)
  pressure : Inside (I ×ˢ Q) p
  control : Inside (I ×ˢ Q) F
  error : ∀ i, Inside (I ×ˢ Q) (E i)
  identity : ∀ i, corrected g W p i = (if i = 2 then F else 0) + E i
  full : Full k F.val (B^2)
  small : ∀ i, Full 0 (E i).val (B^2*δ^2)

theorem CompactData.lower [Fintype J] {g : Fin 3 → Smooth (SpaceTime 3)}
    {W : J → Wave D I Q 2} {p F : Smooth (SpaceTime 3)} {E : Fin 3 → Smooth (SpaceTime 3)}
    {j : ℕ} (hw : CompactData k B δ g W p F E) (hj : j ≤ k) :
    CompactData j B δ g W p F E :=
  ⟨fun i => (hw.wave i).lower hj,hw.pressure,hw.control,hw.error,hw.identity,
    hw.full.lower hj,hw.small⟩

end NavierStokes.Three
