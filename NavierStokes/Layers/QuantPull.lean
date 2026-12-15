module

public import NavierStokes.Layers.InnerGap
public import NavierStokes.NormalWave.Mode
public import NavierStokes.NormalWave.Spin
import Mathlib.Tactic.Ring

@[expose] public section

open Set Filter Topology
open scoped RealInnerProductSpace ContDiff
noncomputable section

namespace NavierStokes.Domain.TubeWidth

open Linear Layers NormalWave

variable {d : ℕ} {D : Domain d} (T : D.TubeWidth) {k : ℕ} {B : ℝ} {A : Flow d}


variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def retract (z : SpaceTime d) : SpaceTime d := (z.1,T.base z.2)

theorem retract_smooth : ContDiff ℝ ∞ T.retract :=
  contDiff_fst.prodMk (T.base_smooth.comp contDiff_snd)

theorem fixed_bound (D : Domain d) {g : Point d → E} (hg : ContDiff ℝ ∞ g) (k : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ OnClosure D k (fun z => g z.2) K := by
  obtain ⟨K,hK,h⟩ := jet_near D.compact_closure
    (f := g) (Eventually.of_forall fun _ => hg.contDiffAt) k
  let L := ContinuousLinearMap.snd ℝ ℝ (Point d)
  have hL : ‖L‖ ≤ 1 := L.opNorm_le_bound zero_le_one fun x => by rw [one_mul];exact norm_snd_le _
  exact ⟨K,hK,fun z hz => jet_linear L hL hg
    ((h.filter_mono (nhds_le_nhdsSet hz)).self_of_nhds)⟩

theorem retract_bound (T : D.TubeWidth) (k : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {f : SpaceTime d → E} {B : ℝ},
      ContDiff ℝ ∞ f → OnClosure D k f B → ∀ z : SpaceTime d, z.2 ∈ T.core →
        JetBound k (f ∘ T.retract) z (K*B) := by
  obtain ⟨C,hC,hc⟩ := jet_near ((isCompact_singleton (x := (0:ℝ))).prod T.core_compact)
    (f := T.retract) (Eventually.of_forall fun _ => T.retract_smooth.contDiffAt) k
  refine ⟨(k.factorial : ℝ) * (C+1)^k,by positivity,?_⟩
  rintro f B hf hb ⟨t,x⟩ hx
  have h₀ := (hc.filter_mono (nhds_le_nhdsSet (show ((0:ℝ),x) ∈ {(0:ℝ)} ×ˢ T.core from ⟨rfl,hx⟩))).self_of_nhds
  let g := fun z : SpaceTime d => f (z + (t,0))
  have hg : ContDiff ℝ ∞ g := hf.comp (contDiff_id.add contDiff_const)
  have hy : T.base x ∈ closure D.carrier := by
    rw [(T.base_eq hx).self_of_nhds]
    exact T.foot_closure (T.core_subset hx)
  have hj : JetBound k g (T.retract (0,x)) B := by
    intro j hj
    unfold g
    rw [iteratedFDeriv_comp_add_right]
    exact hb _ (by simp [retract,hy]) j hj
  have he := jet_comp T.retract_smooth.contDiffAt hg (show 1 ≤ C+1 by linarith)
    (h₀.mono (by linarith)) hj
  have hh : g ∘ T.retract = (fun z => (f ∘ T.retract) (z + (t,0))) := by
    funext z
    simp [g,retract]
  rw [hh,mul_right_comm] at he
  intro j hj'
  have he' := he j hj'
  rw [iteratedFDeriv_comp_add_right] at he'
  simpa only [Prod.mk_add_mk,zero_add,add_zero] using he'

theorem space_differential {g : ℝ → Point d → E} (hg : ContDiff ℝ ∞ g.uncurry)
    (z : SpaceTime d) (v : Point d) :
    fderiv ℝ (g z.1) z.2 v = fderiv ℝ g.uncurry z (0,v) := by
  have ha : HasFDerivAt (fun y => (z.1,y)) (ContinuousLinearMap.inr ℝ ℝ (Point d)) z.2 :=
    (hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _)
  exact DFunLike.congr_fun (((hg.differentiable (by simp) z).hasFDerivAt).comp _ ha).fderiv v

theorem space_jet {g : ℝ → Point d → E} (hg : ContDiff ℝ ∞ g.uncurry)
    (z : SpaceTime d) (h : JetBound (k+1) g.uncurry z B) :
    JetBound k (fun y : SpaceTime d => fderiv ℝ (g y.1) y.2) z B := by
  let L := ContinuousLinearMap.inr ℝ ℝ (Point d)
  let R := (ContinuousLinearMap.compL ℝ (Point d) (SpaceTime d) E).flip L
  have hr : ‖R‖ ≤ 1 := by
    apply R.opNorm_le_bound zero_le_one
    intro f
    have hl : ‖L‖ ≤ 1 := L.opNorm_le_bound zero_le_one fun y => by simp [L,Prod.norm_def]
    exact (f.opNorm_comp_le L).trans (by rw [one_mul];exact mul_le_of_le_one_right (norm_nonneg _) hl)
  have hd : JetBound k (fderiv ℝ g.uncurry) z B := by
    intro j hj
    rw [norm_iteratedFDeriv_fderiv]
    exact h _ (Nat.succ_le_succ hj)
  have he : (fun y : SpaceTime d => fderiv ℝ (g y.1) y.2) = R ∘ fderiv ℝ g.uncurry :=
    funext fun y => ContinuousLinearMap.ext fun v => space_differential hg y v
  rw [he]
  exact (hd.map (hg.fderiv_right (by simp)).contDiffAt R).mono (mul_le_of_le_one_left h.nonneg hr)

end NavierStokes.Domain.TubeWidth
