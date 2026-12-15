module

public import NavierStokes.Layers.OuterSupport
public import NavierStokes.Remainder.RapidFamily

/-! # Outer flow, control, and regular remainder before the layer is added -/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
noncomputable section

namespace NavierStokes.Layers

open Domain Domain.TubeWidth

variable {d : ℕ} {J K : Type} {ε κ t θ : ℝ}


structure OuterResponse (D : Domain d) (Q : Set (Point d)) (ε : ℝ)
    (x y : D.VGraph) (Y : Family d) where
  A : Family d
  R : Family d
  U : Flow d
  p : ℝ → ℝ → Point d → ℝ
  F : ℝ → SpaceTime d → Point d
  P : ℝ → ℝ → Point d → SpatialEnd d
  lead : OuterBounds D ε A
  reg : OuterBounds D ε R
  base : ContDiff ℝ ∞ U.uncurry
  pressure : ∀ δ, ContDiff ℝ ∞ (p δ).uncurry
  smooth : ∀ δ, ContDiff ℝ ∞ (F δ)
  compact : ∀ δ, HasCompactSupport (F δ)
  support : ∀ δ, tsupport (F δ) ⊆ Ioo 0 ε ×ˢ Q
  split : ∀ δ, Y δ = δ⁻¹ • A δ + R δ
  sol : OuterSol D ε Y
  primitive : ∀ δ, ContDiff ℝ ∞ (P δ).uncurry
  primitiveBound : OuterBound D ε P
  rateBound : OuterBound D ε (fun δ t x =>
    deriv (fun s => P δ s x) t - (δ^2)⁻¹ • fderiv ℝ (A δ t) x)
  residual : ∃ C : ℝ, 0 ≤ C ∧ ∀ δ, 0 < δ → δ ≤ 1 → ∀ t ∈ Icc 0 ε, ∀ z ∈ D.carrier,
    ‖D.pointNS (Y δ) (p δ) t z - F δ (t,z)‖ ≤ δ * C
  initial : ∀ δ, Y δ 0 =ᵐ[D.bulk] D.VEmbed x
  terminal : ∀ δ, Y δ ε =ᵐ[D.bulk] D.VEmbed y
  tail : ∃ s ∈ Ico 0 ε, ∀ t ∈ Ioc s ε, ∀ δ,
    Y δ t = U t ∧ ∀ z ∈ D.carrier, D.pointNS (Y δ) (p δ) t z = F δ (t,z)

variable {D : Domain d} {B Q : Set (Point d)} {x y : D.VGraph}
  {I M : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype M]
  {a : FourierSum d I} {b : FourierSum d J} {b₁ : FourierSum d K}
  {b₂ : FourierSum d M} {S : D.SlowFlow B Q ε κ} (G : S.Ambient) {Z : Flow d}
  {hZ : ContDiff ℝ ∞ Z.uncurry}

theorem outerResponse (hB : D.IsInteriorControl B) (hsub : closure B ⊆ Q)
    (hQ : D.IsInteriorControl Q) (he : 0 < ε)
    (hx : S.U 0 =ᵐ[D.bulk] D.VEmbed x) (hy : S.U ε =ᵐ[D.bulk] D.VEmbed y)
    (hz : ∀ i, avg (a.g i) = 0)
    (C : Cancellation D ε (a.pair G.U G.field))
    (E : Cancellation D ε (orderZero a b C.c G.U Z G.field hZ))
    (H : Exterior D B ε (outerZ a b b₁ b₂)) (hs : tsupport Z ⊆ Ioo 0 ε)
    (hd : ∀ t ∈ Icc 0 ε, ∀ x ∈ D.carrier, Piola.div (Z t) x = 0) :
    Nonempty (OuterResponse D Q ε x y (outerY G.U a b b₁ b₂ C.c Z E.c)) := by
  choose F hF hc hf heq using H.force hB hsub hQ
  let p := fun δ => H.pressure δ + G.p - mixedPressure C E δ
  let Y := outerY G.U a b b₁ b₂ C.c Z E.c
  have hinit {t} (ht : t ∈ Icc 0 ε) (hn : t ∉ Ioo 0 ε) (δ : ℝ) :
      Y δ t =ᵐ[D.bulk] S.U t := by
    change outerY _ _ _ _ _ _ _ _ δ t =ᵐ[D.bulk] _
    rw [(outerY_quiet C E H hs hn).self_of_nhds]
    exact (ae_restrict_mem D.isOpen.measurableSet).mono fun _ hm =>
      (G.eq t ht (subset_closure hm)).symm
  refine ⟨{
    A := a.run
    R := regularOuter G.U b b₁ b₂ C.c Z E.c
    U := G.U
    p := p
    F := fun δ => F δ + S.f
    P := a.gradPrimitive
    lead := OuterBounds.modes _
    reg := regularOuter_bounds ε D b b₁ b₂ C.c E.c G.field hZ
    base := G.field
    pressure := fun δ => ((H.pressure_smooth δ).add G.pressure).sub (mixedPressure_smooth C E δ)
    smooth := fun δ => (hF δ).add S.force
    compact := fun δ => (hc δ).add S.compact
    support := fun δ => (tsupport_add _ _).trans (union_subset (hf δ) S.support)
    split := outerY_decomposition a b b₁ b₂ C.c E.c G.U Z
    sol := outerY_sol C E H G.sol hd
    primitive := a.gradPrimitive_smooth
    primitiveBound := a.gradPrimitive_bound ε D
    rateBound := (a.gradSlowRate_bound ε D).congr (fun δ t z _ => a.gradPrimitive_deriv hz δ t z)
    residual := ?_
    initial := fun δ => (hinit (left_mem_Icc.mpr he.le) (fun h => h.1.false) δ).trans hx
    terminal := fun δ => (hinit (right_mem_Icc.mpr he.le) (fun h => h.2.false) δ).trans hy
    tail := ?_
    }⟩
  · obtain ⟨M,hM,h⟩ := outerResidual_bound ε D a b b₁ b₂ C.c E.c G.field hZ
    refine ⟨M,hM,fun δ hδ hδ' t ht z hz' => ?_⟩
    unfold p
    rw [outer_identity C E H (p := G.p) (flow_slice G.pressure t) hδ hz',
      heq δ t ht z hz',G.ns t ht z hz',Pi.add_apply,add_sub_cancel_left,
      norm_smul,Real.norm_of_nonneg hδ.le]
    exact mul_le_mul_of_nonneg_left (h δ hδ hδ' t ht z hz') hδ.le
  · refine (tail_of_eventually (P := fun t => t ≤ ε → ∀ δ,
        Y δ t = G.U t ∧ ∀ z ∈ D.carrier, D.pointNS (Y δ) (p δ) t z = (F δ + S.f) (t,z)) he ?_).imp
        fun s h => ⟨h.1,fun t ht => h.2 t ht ht.2⟩
    have ht : ε ∉ Ioo 0 ε := fun h => h.2.false
    filter_upwards [outerY_quiet C E H hs ht,outer_final_zero C E H hs G.p,
      lt_mem_nhds he] with t ht' hz' hpos h δ
    refine ⟨ht' δ,fun z hm => ?_⟩
    exact (hz' δ z hm).trans (congrArg₂ (· + ·)
        (heq δ t ⟨hpos.le,h⟩ z hm) (G.ns t ⟨hpos.le,h⟩ z hm))


end NavierStokes.Layers
