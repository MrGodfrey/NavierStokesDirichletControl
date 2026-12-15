module

public import NavierStokes.BoundaryDirection.LinearCorrection
import Mathlib.Tactic.Abel

/-!
# The forced equation of the zero-trace complement

Subtract the smooth wall extension from the strong trajectory. The pressure drops out on divergence-free tests, while the primitive still holds at every time.
-/

@[expose] public section

open Set Filter MeasureTheory
open scoped ContDiff RealInnerProductSpace Topology

noncomputable section

namespace NavierStokes.BoundaryDirection

variable {d : ℕ}

open Domain Linear Linear.Boundary NormalWave Pressure Strong
open Remainder (bodyJet bodyJet_rep bodyJet_fst totalJet totalJet_fst)

variable {D : Domain d} {a b t R : ℝ}

variable {B A : Background d} {x : D.VGraph} {v : ℝ → D.VGraph} {e : D.Path}

theorem wall_equation [NeZero d] {w : D.VGraph} {r f : D.Velocity} {p : D.Bulk ℝ}
    (h : MomentumAt D B t w.val r p f) (z : D.VGraph) :
    ⟪z,w⟫ + ⟪D.massInclusion z,r⟫ = ⟪D.massInclusion z,f + B.forward D t w⟫ := by
  have hz : D.divergence (D.vToDirichlet z) = 0 :=
    (D.divergence_eq_zero_iff _).mpr z.property
  specialize h (D.vToDirichlet z)
  rw [← D.divergence_val,hz] at h
  change ⟪w.val.snd,z.val.snd⟫ - ⟪_,(0 : D.Bulk ℝ)⟫ = ⟪_,z.val.fst⟫ at h
  rw [inner_zero_right,sub_zero,real_inner_comm,real_inner_comm z.val.fst] at h
  rw [D.VGraph_inner,h,Linear.Boundary.forward_eq]
  change ⟪z.val.fst,w.val.fst⟫ + _ + ⟪z.val.fst,r⟫ =
    ⟪z.val.fst,f + (w.val.fst - Linear.Boundary.transport D B t w.val)⟫
  simp only [inner_sub_right,inner_add_right]
  abel

theorem jet_primitive {u : ℝ → D.gradientGraph (Point d)}
    (h : StrongState D a b u e R) (ht : t ∈ Icc a b) :
    D.H1Embed (u t) = D.H1Embed (u a) + ∫ r in Ioc a t, e r := by
  refine ext_inner_left ℝ fun z => ?_
  let L := innerSL ℝ z
  have hac := L.lipschitzWith.comp_absolutelyContinuousOnInterval
    (h.ac.mono (uIcc_subset_uIcc_left (Icc_subset_uIcc ht)))
  have he := hac.integral_deriv_eq_sub
  have hm := Energy.timeMeasure_Ioc_le (show a ≤ a from le_rfl) ht.2
  have hd : ∀ᵐ r ∂volume.restrict (Ioc a t),
      deriv (L ∘ D.H1Embed ∘ u) r = ⟪z,e r⟫ := by
    filter_upwards [ae_mono hm h.derivative] with r hr
    exact (L.hasFDerivAt.comp_hasDerivAt r hr).deriv
  rw [intervalIntegral.integral_of_le ht.1,integral_congr_ae hd,
    integral_inner ((h.rate.mem.mono_measure hm).integrable (by norm_num))] at he
  rw [inner_add_right,he]
  exact (add_sub_cancel (L (D.H1Embed (u a))) (L (D.H1Embed (u t)))).symm

theorem WallEvolution.solve [NeZero d] (H : WallEvolution D B A a b x v e R) :
    Solution D.massInclusion (B.forward D) a b (v a) (counterLoad D B A) v (e-bodyRate D A) := by
  have hr : MemLp (bodyRate D A) 2 (timeMeasure a b) :=
    (bodySlice_memLp D (timePartial_smooth A.smooth).continuous a b).mono_measure
      (Measure.restrict_mono Ioo_subset_Icc_self le_rfl)
  refine ⟨rfl,?_,H.state.rate.mem.sub hr,?_,?_⟩
  · have hi : Isometry D.toH1Graph := fun _ _ => rfl
    apply hi.isEmbedding.continuousOn_iff.mpr
    refine (H.state.continuous.sub (Remainder.bodyJet_continuous D A).continuousOn).congr ?_
    intro t _
    rw [Pi.sub_apply,totalJet,add_sub_cancel_left]
    rfl
  · intro t ht
    have h₁ := jet_primitive H.state ht
    change (totalJet D A v t).val.fst = (totalJet D A v a).val.fst + _ at h₁
    rw [totalJet_fst,totalJet_fst,Remainder.body_primitive D A ht.1] at h₁
    have hm := Energy.timeMeasure_Ioc_le (show a ≤ a from le_rfl) ht.2
    rw [integral_sub' ((H.state.rate.mem.mono_measure hm).integrable (by norm_num))
      ((hr.mono_measure hm).integrable (by norm_num))]
    change D.VEmbed (v t) = D.VEmbed (v a) + (_ - ∫ r in Ioc a t,
      bodySlice D (timePartial_smooth A.smooth).continuous r)
    exact add_left_cancel (h₁.trans (by abel))
  obtain ⟨p,_,hp⟩ := H.pressure
  filter_upwards [hp] with t ht
  exact wall_equation (momentum_diff (u := (bodyJet D A t).val) (v := (v t).val) ht
    (body_momentum D B A t))

end NavierStokes.BoundaryDirection
