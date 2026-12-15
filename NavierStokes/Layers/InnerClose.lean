module

public import NavierStokes.Layers.InnerResidual

/-! # Closing the analytic estimates with three finite rosters -/

@[expose] public section
noncomputable section

open Set Filter
open scoped ContDiff Topology RealInnerProductSpace

namespace NavierStokes.Domain.SlipFamily

open Layers TubeWidth

variable {d : ℕ} {D : Domain d} {B : Set (Point d)} {ε κ : ℝ}
    (S : D.SlipFamily B (Ioo 0 ε) κ) (T : D.TubeWidth)
    {I J H : Type} [Fintype I] [Fintype J] [Fintype H]
    {R : Roster d ε I} {V : Roster d ε J} {W : Roster d ε H}
    {Y : Family d} {A C : VectorSheet d} {P Q : ScalarRun d}

def slowLayer (R : Roster d ε I) (V : Roster d ε J) (W : Roster d ε H) : Family d :=
  supplement (R.physical T) (supplement (V.physical T) (W.physical T))

theorem close_layer (hε : 0 < ε) (hκ : 0 ≤ κ)
    (hY : ∀ δ, ContDiff ℝ ∞ (Y δ).uncurry)
    (hk : R.Tangent D) (hm : V.Tangent D) (hw : W.Tangent D)
    (hp : T.ScalarPatch ε P A) (hq : T.ScalarPatch ε Q C)
    (hr : Decays (fun s => S.firstResidual T (R.physical T) P Y
      (supplement (V.physical T) (W.physical T)) s + T.gradientTerm ε Q s +
        s.δ • T.heatTerm ε (V.physical T) s))
    (hwall : ∀ δ, 0 < δ → δ ≤ 1 → ∀ t ∈ Icc 0 ε, ∀ x ∈ frontier D.carrier,
      Y δ t x + S.fastLayer T (slowLayer T R V W) δ t x = 0) :
    Nonempty (LayerResponse D ε κ Y) := by
  have h₁ := (R.physical_spatial T hk).toOrdered
  have h₂ := (V.physical_spatial T hm).toOrdered
  have h₃ := (W.physical_spatial T hw).toOrdered
  have hK := h₁.supplement (h₂.supplement h₃)
  have hs : Sol D (R.physical T) := fun _ h t _ hx => R.physical_div T hk h t hx
  have ht : Sol D (V.physical T) := fun _ h t _ hx => V.physical_div T hm h t hx
  have hu : Sol D (W.physical T) := fun _ h t _ hx => W.physical_div T hw h t hx
  have hz : Sol D (slowLayer T R V W) :=
    hs.add_scale (ht.add_scale hu h₂.toRegular h₃.toRegular id) h₁.toRegular
      (h₂.supplement h₃).toRegular id
  have hf : TubeWidth.Quiet ε (S.lead T) := (S.principal T).physical_quiet T
  refine S.layerResponse T (P := layerPressure P Q) hε hκ hY hK
    (fun δ => ((contDiff_const (c := δ⁻¹)).smul (hp.smooth δ)).add (hq.smooth δ))
    (fun δ t x hx => ?_) ((hp.quiet.scale (fun δ => δ⁻¹)).add hq.quiet)
    ((hf.scale (fun δ => δ⁻¹)).add ((R.physical_quiet T).add
      (((V.physical_quiet T).add ((W.physical_quiet T).scale id)).scale id)))
    hwall (S.fast_sol T hK hz) (S.physical_residual T h₁ h₂ h₃ hp hq hr (T.last_heat hw))
  simp [layerPressure,hp.off δ t x hx,hq.off δ t x hx]

end NavierStokes.Domain.SlipFamily
