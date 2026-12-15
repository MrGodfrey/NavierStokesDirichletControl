module

public import NavierStokes.Layers.CollarTruncate

/-! # Tail identities and conservation of the profile integral -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

namespace NavierStokes.Domain.TubeWidth

variable {d : ℕ} {D : Domain d} (T : D.TubeWidth) (P : D.TailProfile)
  {δ z : ℝ} {y : Point d}

theorem truncate_end (hδ : 0 < δ) :
    ∀ᶠ s in atTop, T.radius / 2 < |δ*s| := by
  filter_upwards [eventually_gt_atTop (T.radius / 2 / δ)] with s hs
  exact ((div_lt_iff₀' hδ).mp hs).trans_le (le_abs_self _)

theorem truncate_support (hδ : 0 < δ) (y : Point d) :
    HasCompactSupport (fun s => (T.truncate P δ).field s y) ∧
    HasCompactSupport (fun s => D.surfaceDiv ((T.truncate P δ).field s) y) := by
  let I := Icc (-(T.radius / 2 / δ)) (T.radius / 2 / δ)
  have h (s : ℝ) (hs : s ∉ I) : (T.truncate P δ).field s = 0 := by
    have h₁ : T.radius / 2 / δ < |s| := lt_of_not_ge fun h => hs (abs_le.mp h)
    exact (T.truncate_off P δ (by
      rw [abs_mul,abs_of_pos hδ]; exact (div_lt_iff₀' hδ).mp h₁)).1
  constructor <;> apply HasCompactSupport.intro (show IsCompact I from isCompact_Icc)
  · intro s hs
    rw [h s hs]
    rfl
  intro s hs
  simp [h s hs,surfaceDiv]

theorem truncate_tail_integral (hδ : 0 < δ) (hz : 0 ≤ z) (hy : y ∈ frontier D.carrier) :
    (∫ s in Ioi z, (T.truncate P δ).field s y) = T.cutoff (δ*z) • P.tail z y := by
  have hc : Continuous (fun s => (T.truncate P δ).field s y) :=
    (T.truncate P δ).smooth.continuous.comp (continuous_id.prodMk (continuous_const (y := y)))
  apply (T.truncate P δ).tail_integral hz hy
    (hc.integrable_of_hasCompactSupport (T.truncate_support P hδ y).1).integrableOn
  exact tendsto_const_nhds.congr' ((T.truncate_end hδ).mono fun s hs =>
    (congrFun (T.truncate_off P δ hs).2.1 y).symm)

theorem fieldDiv_continuous (y : Point d) :
    Continuous (fun s => D.surfaceDiv (P.field s) y) :=
  (surfaceDiv_family (D := D) (F := P.field) P.smooth).continuous.comp
    (f := fun s => (s,y)) (continuous_id.prodMk (continuous_const (y := y)))

theorem truncate_Q_integral (hδ : 0 < δ) (hz : 0 ≤ z) (hy : y ∈ frontier D.carrier) :
    (∫ s in Ioi z, D.surfaceDiv ((T.truncate P δ).field s) y) = T.cutoff (δ*z) * P.Q z y := by
  have hc : Continuous (fun s => D.surfaceDiv ((T.truncate P δ).field s) y) :=
    fieldDiv_continuous (T.truncate P δ) y
  rw [← T.truncate_Q]
  apply (T.truncate P δ).Q_integral hz hy
    (hc.integrable_of_hasCompactSupport (T.truncate_support P hδ y).2).integrableOn
  exact tendsto_const_nhds.congr' ((T.truncate_end hδ).mono fun s hs =>
    (congrFun (T.truncate_off P δ hs).2.2 y).symm)

theorem truncate_integral (hδ : 0 < δ) (hy : y ∈ frontier D.carrier)
    (hi : IntegrableOn (fun s => P.field s y) (Ioi 0))
    (ht : Tendsto (fun s => P.tail s y) atTop (𝓝 0)) :
    (∫ s in Ioi 0, (T.truncate P δ).field s y) = ∫ s in Ioi 0, P.field s y := by
  rw [T.truncate_tail_integral P hδ le_rfl hy,P.tail_integral le_rfl hy hi ht,mul_zero,
    show T.cutoff 0 = 1 from T.cutoff.eventuallyEq_one.self_of_nhds,one_smul]

end NavierStokes.Domain.TubeWidth
