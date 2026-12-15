module

public import NavierStokes.Layers.QuantParity
import Mathlib.Tactic.Ring

@[expose] public section

open Set Filter Topology
open scoped RealInnerProductSpace ContDiff
noncomputable section

namespace NavierStokes.Domain.TubeWidth

open Linear Layers NormalWave

variable {d : ℕ} {D : Domain d} (T : D.TubeWidth) {k : ℕ} {B : ℝ} {A : Flow d}


variable {f : Profile}

theorem slowHeat_smooth (ha : ContDiff ℝ ∞ A.uncurry) (hf : Cell f) (δ : ℝ) :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ × Point d =>
      T.slowHeat A f δ (T.depth p.2.2 / δ) p.1 p.2.1 p.2.2) := by
  apply contDiff_iff_contDiffAt.mpr
  rintro ⟨θ,t,x⟩
  by_cases hx : x ∈ T.tube
  · let p := (θ,t,x)
    let u := fun t => T.mainWeight (A t)
    let v := fun t => T.tailWeight (A t)
    have hu : ContDiff ℝ ∞ u.uncurry := T.mainWeight_family ha
    have hv : ContDiff ℝ ∞ v.uncurry := T.tailWeight_family ha
    have hd := ((T.depth_smooth hx).comp (f := fun q : ℝ × ℝ × Point d => q.2.2) p
      (contDiffAt_snd.comp p contDiffAt_snd)).div_const δ
    have hq := hd.prodMk contDiffAt_fst
    have hg := hf.radialTail_spec.1
    exact ((hf.smooth.contDiffAt.comp p hq).smul
      ((ambientHeat_smooth hu).comp contDiff_snd).contDiffAt).add
      (((contDiffAt_const (c := δ)).smul ((hg.smooth.contDiffAt.comp p hq).smul
        ((ambientHeat_smooth hv).comp contDiff_snd).contDiffAt)).sub
      ((hg.dz_mem.smooth.contDiffAt.comp p hq).smul
        ((T.curvature_smooth hv (fun _ _ hy => T.extend_zero (T.tailJet_capped _) hy)).comp
          contDiff_snd).contDiffAt))
  · have hn : x ∉ T.core := fun h => hx (T.core_subset h)
    apply (contDiffAt_const (c := (0:Point d))).congr_of_eventuallyEq
    filter_upwards [(continuous_snd.comp continuous_snd).continuousAt.eventually
      (T.core_compact.isClosed.isOpen_compl.eventually_mem hn)] with p hp
    exact T.slowHeat_off _ _ _ _ _ _ hp

theorem slowGrad_smooth (ha : ContDiff ℝ ∞ A.uncurry) (hf : Cell f) (δ : ℝ) :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ × Point d =>
      T.slowGrad A f δ (T.depth p.2.2 / δ) p.1 p.2.1 p.2.2) := by
  apply contDiff_iff_contDiffAt.mpr
  rintro ⟨θ,t,x⟩
  by_cases hx : x ∈ T.tube
  · let p := (θ,t,x)
    let u := fun t => T.mainWeight (A t)
    let v := fun t => T.tailWeight (A t)
    have hu : ContDiff ℝ ∞ u.uncurry := T.mainWeight_family ha
    have hv : ContDiff ℝ ∞ v.uncurry := T.tailWeight_family ha
    have hd := ((T.depth_smooth hx).comp (f := fun q : ℝ × ℝ × Point d => q.2.2) p
      (contDiffAt_snd.comp p contDiffAt_snd)).div_const δ
    have hq := hd.prodMk contDiffAt_fst
    have hg := hf.radialTail_spec.1
    exact (((hf.smooth.contDiffAt.comp p hq).smul
      ((spatial_smooth hu).comp contDiff_snd).contDiffAt).add
      ((contDiffAt_const (c := δ)).smul ((hg.smooth.contDiffAt.comp p hq).smul
        ((spatial_smooth hv).comp contDiff_snd).contDiffAt))).add
      ((hg.dz_mem.smooth.contDiffAt.comp p hq).smul
        ((T.normalOp_smooth hv).comp
          contDiff_snd).contDiffAt)
  · have hn : x ∉ T.core := fun h => hx (T.core_subset h)
    apply (contDiffAt_const (c := (0:Piola.End d))).congr_of_eventuallyEq
    filter_upwards [(continuous_snd.comp continuous_snd).continuousAt.eventually
      (T.core_compact.isClosed.isOpen_compl.eventually_mem hn)] with p hp
    exact T.slowGrad_off _ _ _ _ _ _ hp

end NavierStokes.Domain.TubeWidth
