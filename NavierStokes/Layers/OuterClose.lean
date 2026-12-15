module

public import NavierStokes.Layers.InnerTransport
public import NavierStokes.Layers.InnerPressure
public import NavierStokes.Layers.OuterSupport
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-! # From the local equations on the collar to the global layer estimates -/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
noncomputable section

namespace NavierStokes.Domain.SlipFamily

open Layers TubeWidth

variable {d : ℕ} {D : Domain d} {B Q : Set (Point d)} {ε κ t θ z : ℝ} {x : Point d}
  (S : D.SlipFamily B (Ioo 0 ε) κ) (T : D.TubeWidth)
  (A : ∀ i, (S.mode i).Ambient)

theorem layerResponse (hε : 0 < ε) (hκ : 0 ≤ κ)
    {Y L : Family d} {P : ScalarRun d}
    (hY : ∀ δ, ContDiff ℝ ∞ (Y δ).uncurry) (hL : T.Ordered (Icc 0 ε) L)
    (hp : ∀ δ, ContDiff ℝ ∞ (P δ).uncurry) (ho : ∀ δ t, ∀ x ∉ T.core, P δ t x = 0)
    (hpq : TubeWidth.Quiet ε P) (hq : TubeWidth.Quiet ε (S.fastLayer T L))
    (hw : ∀ δ, 0 < δ → δ ≤ 1 → ∀ t ∈ Icc 0 ε, ∀ x ∈ frontier D.carrier,
      Y δ t x + S.fastLayer T L δ t x = 0)
    (hd : ∀ δ, 0 < δ → ∀ t, ∀ x ∈ D.carrier, Piola.div (S.fastLayer T L δ t) x = 0)
    (hr : Decays (T.heatTerm ε (S.fastLayer T L) + T.gradientTerm ε P +
      T.transportTerm ε Y (S.fastLayer T L))) : Nonempty (LayerResponse D ε κ Y) := by
  have h := S.fastLayer_regular T isCompact_Icc hL
  obtain ⟨C,hC,hc⟩ := S.fastLayer_bounds T isCompact_Icc hκ hL
  obtain ⟨p,hp₀,hp₁,hp₂⟩ := hr
  have hi := (hq 0 (fun h => h.1.false)).self_of_nhds
  obtain ⟨s,hs,hs'⟩ := tail_of_eventually hε
    ((hq ε (fun h => h.2.false)).and (hpq ε (fun h => h.2.false)))
  refine ⟨⟨S.fastLayer T L,P,max C p.1,p.2,hC.trans (le_max_left ..),hp₁,
    fun δ _ _ => h.smooth δ,fun δ _ _ => hp δ,
    fun δ _ _ => fun _ _ => congrFun (hi δ) _,⟨s,hs,fun δ _ _ t ht =>
      ⟨fun _ _ => congrFun ((hs' t ht).1 δ) _,fun _ _ => congrFun ((hs' t ht).2 δ) _⟩⟩,hw,
    fun δ hδ _ t _ => hd δ hδ t,?_,?_⟩⟩
  · intro δ hδ hδ' t ht x hx
    obtain ⟨h₁,h₂⟩ := hc δ hδ hδ' t ht x hx
    exact ⟨h₁.trans (le_max_left ..),h₂.trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right (le_max_left ..) hδ.le))⟩
  · intro δ hδ hδ' t ht x hx
    rw [layer_residual (hY δ) (h.smooth δ) t hx,add_assoc
      (deriv (fun u => S.fastLayer T L δ u x) t -
       D.vectorLaplace (S.fastLayer T L δ t) x + gradient (P δ t) x)]
    have henv : 0 ≤ envelope D p.2 δ x := (Real.exp_pos _).le
    by_cases hg : x ∈ T.core
    · let r : T.Sample (Icc 0 ε) := ⟨δ,t,x,hδ,hδ',ht,hx,hg⟩
      exact ((hp₂ r).trans (r.envelope_le hp₀ hp₁)).trans
        (mul_le_mul_of_nonneg_right (le_max_right ..) henv)
    · have hg' : P δ t =ᶠ[𝓝 x] fun _ => 0 :=
        (T.core_compact.isClosed.isOpen_compl.eventually_mem hg).mono fun _ hy => ho δ t _ hy
      have h0 : gradient (P δ t) x = 0 := by simp [gradient,hg'.fderiv_eq]
      have hz := h.thermal_off δ t hg hx
      unfold thermal at hz
      rw [hz,h0,h.off δ t x hg,h.gradient_off δ t hg,map_zero,zero_apply,
        add_zero,add_zero,norm_zero]
      exact mul_nonneg (hC.trans (le_max_left ..)) henv

end NavierStokes.Domain.SlipFamily
