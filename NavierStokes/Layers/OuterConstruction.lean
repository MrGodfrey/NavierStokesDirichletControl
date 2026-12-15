module

public import NavierStokes.Layers.OuterRapid
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Passing from the two stages of the layer construction to physical estimates -/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
noncomputable section

namespace NavierStokes.Domain

open Layers TubeWidth

variable {d : ℕ} {D : Domain d} {B Q : Set (Point d)} {ε κ t : ℝ}


/-- Interface between the construction of the boundary layers and the outer flow.
The second mixed correction is chosen only after the mean trace has been fixed. -/
def InnerConstruction (D : Domain d) : Prop :=
  ∀ {B Q : Set (Point d)} {ε κ : ℝ}, 0 < ε → 0 ≤ κ →
  ∀ (S : D.SlowFlow B Q ε κ) (T : D.TubeWidth) (G : S.Ambient)
    (A : ∀ i, (S.A.mode i).Ambient) (b : FourierSum d (Fin S.A.count)),
    D.OuterHarmonic ε b →
    (∀ i, b.g i = wave (S.A.n i) (-1 / root (S.A.n i))) →
    (∀ i, avg (b.g i) = 0) →
    (∀ i t, t ∈ Icc 0 ε → ∀ x ∈ frontier D.carrier,
      ⟪D.normal x,b.F i t x⟫ = D.surfaceDiv (S.A.amplitudeLift T i t) x) →
  ∀ c : FourierSum d (Fin S.A.count), D.OuterTangent ε c →
  ∃ (J K : Type) (_ : Fintype J) (_ : Fintype K)
    (b₁ : FourierSum d J) (b₂ : FourierSum d K) (Z : Flow d),
    D.OuterHarmonic ε b₁ ∧ D.OuterHarmonic ε b₂ ∧
    ContDiff ℝ ∞ Z.uncurry ∧ tsupport Z ⊆ Ioo 0 ε ∧
    (∀ t ∈ Icc 0 ε, ∀ x ∈ D.carrier, Piola.div (Z t) x = 0) ∧
    (∀ t ∈ Icc 0 ε, ∀ x ∈ frontier D.carrier, ⟪D.normal x,Z t x⟫ = 0) ∧
    ∀ M : Type, ∀ [Fintype M], ∀ c₂ : FourierSum d M, D.OuterTangent ε c₂ →
      Nonempty (LayerResponse D ε κ (outerY G.U
        (cosineModes S.A.n (fun i => (A i).U) (fun i => (A i).field)) b b₁ b₂ c Z c₂))

theorem InnerConstruction.buildsLayers [NeZero d] (h : D.InnerConstruction) : D.BuildsLayers := by
  intro K hK
  have hk : 0 < K / 48 := by positivity
  refine ⟨K/48,hk,?_⟩
  intro B Q ε x y hB hsub hQ he S hx hy
  obtain ⟨T⟩ := D.tubeWidth_exists
  obtain ⟨G⟩ := S.ambient
  let A : ∀ i, (S.A.mode i).Ambient := fun i => (S.A.mode i).ambient.some
  let a := cosineModes S.A.n (fun i => (A i).U) (fun i => (A i).field)
  have ha : ∀ i, avg (a.g i) = 0 :=
    fun i => avg_wave_ne (n := (S.A.n i:ℤ)) (by exact_mod_cast (S.A.positive i).ne') 1
  obtain ⟨b,hb,hphase,havg,hwall⟩ := S.A.leading_repair T
  obtain ⟨C,hc⟩ := first_cancellation T S.A.positive (A := fun i => (A i).U)
    (fun i => (A i).field) (fun i => (A i).support) G.field
  obtain ⟨J,J',iJ,iJ',b₁,b₂,Z,h₁,h₂,hZ,hs,hd,_,layer⟩ :=
    h he hk.le S T G A b hb hphase havg hwall C.c C.tangent
  obtain ⟨E⟩ := second_cancellation T S.A.positive (A := fun i => (A i).U)
    (fun i => (A i).field) (fun i => (A i).support) G.field hZ hb havg (c := C.c) hc
  obtain ⟨L⟩ := layer _ E.c E.tangent
  obtain ⟨H⟩ := (Exterior.leading S.A A).combine hb h₁ h₂
  obtain ⟨O⟩ := outerResponse G hB hsub hQ he hx hy ha C E H hs hd
  exact O.rapid_family L (by linarith)

end NavierStokes.Domain
