module

public import NavierStokes.Potential.PathImplicit

/-! Endpoint regularity of any continuous family of autonomous trajectories. -/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ContDiff

noncomputable section

namespace NavierStokes.Domain

open Potential

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {d : ℕ} {D : Domain d}

theorem endpoint_smooth {V : E × Point d → E × Point d}
    (hv : ContDiffOn ℝ ∞ V (D.closedTube E))
    (w : E × Point d → ℝ → E × Point d)
    (hc : ContinuousOn w.uncurry (D.closedTube E ×ˢ univ))
    (h0 : ∀ x ∈ D.closedTube E, w x 0 = x)
    (hs : ∀ x ∈ D.closedTube E, ∀ t, w x t ∈ D.closedTube E)
    (hd : ∀ x ∈ D.closedTube E, ∀ t, HasDerivAt (w x) (V (w x t)) t) :
    ContDiffOn ℝ ∞ (fun x => w x 1) (D.closedTube E) := by
  classical
  let g := fun x => if hx : x ∈ D.closedTube E then
    (⟨fun s => w x s.val,(continuous_iff_continuousAt.mpr
      (fun s => (hd x hx s).continuousAt)).comp continuous_subtype_val⟩ : UnitPath (E × Point d))
    else 0
  have hg x (hx : x ∈ D.closedTube E) (s : Icc (0:ℝ) 1) : g x s = w x s.val := by
    unfold g
    rw [dite_eq_left hx]
    rfl
  have hcont : ContinuousOn g (D.closedTube E) := by
    rw [continuousOn_iff_continuous_domRestrict]
    apply ContinuousMap.continuous_of_continuous_uncurry
    let q := fun p : D.closedTube E × Icc (0:ℝ) 1 => (p.1.val,p.2.val)
    have hq : Continuous q :=
      (continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd)
    exact (hc.comp_continuous hq (fun p => ⟨p.1.property,mem_univ _⟩)).congr
      (fun p => (hg _ p.1.property p.2).symm)
  have hm : MapsTo g (D.closedTube E) (D.tracks E) := by
    intro x hx s
    rw [hg x hx]
    exact hs x hx _
  have he (x) (hx : x ∈ D.closedTube E) :
      g x - pathPrimitive (pathMap V (g x)) = ContinuousLinearMap.const
        (R := ℝ) (Icc (0:ℝ) 1) x := by
    ext1 t
    rw [ContinuousMap.sub_apply,hg x hx,pathPrimitive_apply]
    let u := pathMap V (g x)
    have hi : (∫ s in 0..t.val, extendPath u s) = w x t.val - w x 0 := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt ?_
        ((extendPath_cont u).intervalIntegrable _ _)
      intro s hs'
      rw [uIcc_of_le t.property.1] at hs'
      have hs'' : s ∈ Icc (0:ℝ) 1 := ⟨hs'.1,hs'.2.trans t.property.2⟩
      rw [extendPath_eq u hs'',pathMap_apply hv (hm hx),hg x hx]
      exact hd x hx s
    rw [hi,h0 x hx,sub_sub_cancel]
    rfl
  have h := path_implicit hv hcont hm he
  let e : UnitPath (E × Point d) →L[ℝ] E × Point d :=
    ContinuousMap.evalCLM ℝ ⟨1,zero_le_one,le_rfl⟩
  exact (e.contDiff.comp_contDiffOn h).congr
    (fun x hx => (hg x hx ⟨1,zero_le_one,le_rfl⟩).symm)

end NavierStokes.Domain
