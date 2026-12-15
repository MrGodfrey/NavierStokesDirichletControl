module

public import NavierStokes.Layers.CollarClosed
public import NavierStokes.Potential.SynthesisJets
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! # Commutation of time differentiation and wall differentiation -/

@[expose] public section
noncomputable section

open Set Filter
open scoped ContDiff Topology

namespace NavierStokes.Domain.ScalarFamily

variable {d : ℕ} {D : Domain d} {F : ℝ → Point d → ℝ} {x : Point d}

theorem wall_space (h : D.ScalarFamily F) (hx : x ∈ closure D.carrier) (i : Fin d) (t : ℝ) :
    D.wallDiff i (F t) x =
      fderivWithin ℝ F.uncurry (univ ×ˢ closure D.carrier) (t,x) (0,D.wallAxis i x) := by
  have hd : HasFDerivAt (fun y : Point d => (t,y))
      (ContinuousLinearMap.inr ℝ ℝ (Point d)) x :=
    (hasFDerivAt_const t x).prodMk (hasFDerivAt_id x)
  have he := ((h.smooth.differentiableOn (by simp) (t,x) ⟨mem_univ _,hx⟩).hasFDerivWithinAt.comp
    x hd.hasFDerivWithinAt (s := closure D.carrier)
      (fun _ hy => ⟨mem_univ _,hy⟩)).fderivWithin (D.uniqueDiffOn_closure x hx)
  change fderivWithin ℝ (F t) (closure D.carrier) x = _ at he
  rw [wallDiff,he]
  rfl

theorem diff_hasDerivAt (h : D.ScalarFamily F) (hx : x ∈ closure D.carrier) (i : Fin d) (t : ℝ) :
    HasDerivAt (fun s => D.wallDiff i (F s) x) (D.wallDiff i (D.familyTimeDiff F t) x) t := by
  let S := (univ : Set ℝ) ×ˢ closure D.carrier
  let G := fderivWithin ℝ F.uncurry S
  let u : ℝ × Point d := (1,0)
  let v : ℝ × Point d := (0,D.wallAxis i x)
  have hu := (uniqueDiffOn_univ (𝕜 := ℝ) (E := ℝ)).prod D.uniqueDiffOn_closure
  have hx' : (t,x) ∈ S := ⟨mem_univ _,hx⟩
  have hc : (t,x) ∈ closure (interior S) := by
    unfold S
    rw [interior_prod_eq,interior_univ,closure_prod_eq,closure_univ]
    exact ⟨mem_univ _,closure_mono
      (interior_maximal subset_closure D.isOpen) hx⟩
  have sym := ((h.smooth (t,x) hx').isSymmSndFDerivWithinAt (by simp) hu hc hx').eq u v
  have hG : DifferentiableWithinAt ℝ G S (t,x) :=
    (h.smooth.fderivWithin hu (by simp : ∞+1 ≤ ∞)).differentiableOn (by simp) _ hx'
  have hd (w : ℝ × Point d) : HasFDerivWithinAt (fun z => G z w)
      (fderivWithin ℝ G S (t,x) |>.flip w) S (t,x) := by
    simpa using hG.hasFDerivWithinAt.clm_apply
      ((hasFDerivAt_const (𝕜 := ℝ) w (t,x)).hasFDerivWithinAt (s := S))
  have ht : HasDerivAt (fun s => G (s,x) v) (fderivWithin ℝ G S (t,x) u v) t :=
    (hd v).comp_hasDerivAt t (f := fun s => (s,x)) (f' := (1,0))
      ((hasDerivAt_id' t).prodMk (hasDerivAt_const t x))
      (Eventually.of_forall fun _ => ⟨mem_univ _,hx⟩)
  rw [h.dt.wall_space hx i t]
  change HasDerivAt _ (fderivWithin ℝ (fun z => G z u) S (t,x) v) t
  rw [(hd u).fderivWithin (hu _ hx')]
  change HasDerivAt _ (fderivWithin ℝ G S (t,x) v u) t
  change fderivWithin ℝ G S (t,x) u v = fderivWithin ℝ G S (t,x) v u at sym
  rw [← sym]
  exact ht.congr_of_eventuallyEq (Eventually.of_forall fun s => h.wall_space hx i s)

end NavierStokes.Domain.ScalarFamily
